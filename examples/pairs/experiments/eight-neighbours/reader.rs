//! Enumerate real files as (visible bits, reported ones). No directed-pair
//! simplification. The two anchor rows are just ordinary rows 0 and 15.
use std::io::{self, Write};
type N = usize;
fn hits(x: N, visible: N, ones: N) -> bool {
    ((x ^ ones) & visible).count_ones() <= 1
}
fn files(n: N) -> Vec<(N, N)> {
    let mut out = Vec::new();
    for keep in 0..1usize << n {
        if keep.count_ones() + 2 != n as u32 {
            continue;
        }
        let mut y = keep;
        loop {
            out.push((keep, y));
            if y == 0 {
                break;
            }
            y = (y - 1) & keep;
        }
    }
    out
}
// In a least sorted list one word must be 0. Translate each possible
// root to zero and search all permutations of the coordinate positions.
fn shape(xs: &[N], n: N) -> u64 {
    fn dfs(xs: &[N], ys: &mut Vec<N>, avail: N, n: N, best: &mut u64) {
        if avail == 0 {
            let mut sorted = ys.clone();
            sorted.sort_unstable();
            let v = sorted.into_iter().fold(0u64, |u, x| (u << n) | x as u64);
            *best = (*best).min(v);
            return;
        }
        let mut bits = avail;
        while bits != 0 {
            let bit = bits & bits.wrapping_neg();
            for (i, v) in ys.iter_mut().enumerate() {
                *v = *v * 2 + N::from(xs[i] & bit != 0)
            }
            dfs(xs, ys, avail ^ bit, n, best);
            for v in ys.iter_mut() {
                *v >>= 1
            }
            bits ^= bit;
        }
    }
    assert!(n * (xs.len() - 1) <= 64);
    let mut best = u64::MAX;
    for root in xs {
        let shifts: Vec<_> = xs.iter().map(|v| v ^ root).collect();
        dfs(&shifts, &mut vec![0; xs.len()], (1 << n) - 1, n, &mut best);
    }
    best
}
fn faces(out: &mut impl Write) -> io::Result<()> {
    let mut counts = vec![0u32; 65536];
    for (keep, y) in files(4) {
        let represented = (0..16)
            .filter(|x| hits(*x, keep, y))
            .fold(0usize, |m, j| m | (1 << j));
        let mut sub = represented;
        loop {
            counts[sub] += 1;
            if sub == 0 {
                break;
            }
            sub = (sub - 1) & represented
        }
    }
    for m in 0..65536 {
        let mut restore = 0usize;
        for j in 0..16 {
            if m >> j & 1 != 0 && counts[m ^ (1 << j)] > 0 {
                restore |= 1 << j
            }
        }
        let c = counts[m];
        let min = N::from(c == 0 && restore == m);
        let code = if min == 0 {
            0
        } else {
            shape(&(0..16).filter(|j| m >> j & 1 == 1).collect::<Vec<_>>(), 4)
        };
        writeln!(out, "0 0 {m} 0 {c} {restore} {min} {code} 0 0")?;
    }
    Ok(())
}
fn report(out: &mut impl Write, key: [N; 4], xs: &[N], n: N) -> io::Result<()> {
    let [kind, piv, m, layout] = key;
    let mut all = 0;
    let mut fixes = vec![0usize; xs.len()];
    for (vis, y) in files(n) {
        let bad: N = xs
            .iter()
            .enumerate()
            .filter(|(_, x)| !hits(**x, vis, y))
            .fold(0, |u, (i, _)| u | (1 << i));
        if bad == 0 {
            all += 1
        }
        if bad.is_power_of_two() {
            fixes[bad.trailing_zeros() as usize] += 1
        }
    }
    let mut restore = 0;
    for (i, c) in fixes.iter_mut().enumerate() {
        *c += all;
        if *c != 0 {
            restore |= 1 << i
        }
    }
    let min = N::from(all == 0 && restore == (1 << xs.len()) - 1);
    let code = if min == 1 { shape(xs, n) } else { 0 };
    writeln!(
        out,
        "{kind} {piv} {m} {layout} {all} {restore} {min} {code} {} {}",
        fixes[0], fixes[1]
    )
}
// All assignments of exterior positions, deduplicated by renaming in
// increasing signature order. This includes the case of one shared site.
fn split(out: &mut impl Write, piv: N, m: N) -> io::Result<()> {
    let positions: Vec<_> = (1..31).filter(|i| m >> i & 1 == 1).collect();
    let n = positions.iter().filter(|&&i| i > 15).count();
    for mut index in 0..n.pow(n as u32) {
        let mut next = 0;
        let mut xs = vec![0, 15];
        let mut key = 0;
        for &t in &positions {
            if t < 16 {
                xs.push(t);
                continue;
            }
            let place = index % n;
            index /= n;
            if place > next {
                break;
            }
            if place == next {
                next += 1
            }
            key = 5 * key + place;
            xs.push((t - 16) | (16 << place));
        }
        if xs.len() == positions.len() + 2 {
            report(out, [2, piv, m, key], &xs, next + 4)?
        }
    }
    Ok(())
}
fn choose(out: &mut impl Write, piv: N, m: N, start: N, options: &[(N, N)]) -> io::Result<()> {
    let mut count = 0;
    let mut repair = 0;
    let mut first = N::MAX;
    for &(allowed, order) in options {
        let bad = m & !allowed;
        if bad == 0 {
            count += 1;
            first = first.min(order)
        } else if bad.is_power_of_two() {
            repair |= bad
        }
    }
    if count > 0 {
        repair = m
    } else {
        first = 0
    }
    let pass = N::from(repair == m && count == 0);
    writeln!(out, "1 {piv} {m} 0 {count} {repair} {pass} {first} 0 0")?;
    if pass != 0 {
        split(out, piv, m)?
    }
    if m.count_ones() < 5 {
        for x in start..31 {
            if x == 15 || x == 16 || x == piv {
                continue;
            }
            choose(out, piv, m | (1 << x), x + 1, options)?
        }
    }
    Ok(())
}
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    faces(&mut out)?;
    let mut options = Vec::new();
    for (keep, y) in files(5) {
        if !hits(0, keep, y) || !hits(15, keep, y) {
            continue;
        }
        let allowed = (0..32)
            .filter(|x| hits(*x, keep, y))
            .fold(0usize, |m, i| m | (1 << i));
        let i = y.trailing_zeros() as usize;
        let j = (keep & !y).trailing_zeros() as usize;
        options.push((allowed, 1 + 4 * i + j));
    }
    assert_eq!(options.len(), 12);
    for p in [17, 19] {
        choose(&mut out, p, 1 << p, 1, &options)?
    }
    report(&mut out, [3, 0, 0, 0], &[0, 15, 51], 6)?;
    for id in 0usize..729 {
        let (mut ones, mut keep) = (0, 0usize);
        for j in 0..6 {
            let d = id / 3usize.pow(j) % 3;
            if d < 2 {
                keep |= 1 << j
            }
            if d == 1 {
                ones |= 1 << j
            }
        }
        if keep.count_ones() < 4 {
            continue;
        }
        let mask = [0, 15, 17, 18, 34]
            .iter()
            .enumerate()
            .filter(|(_, x)| hits(**x, keep, ones))
            .fold(0usize, |a, (i, _)| a | (1 << i));
        writeln!(out, "4 0 {id} 0 {mask} 0 0 0 0 0")?;
    }
    out.flush()
}

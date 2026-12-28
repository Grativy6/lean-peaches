// Low bits arrive first. Each u64 mask lists all words seen at one drawer.
use std::collections::BTreeMap;
type Types = BTreeMap<u64, usize>;
fn freq(xs: &[u64]) -> Types {
    let mut f = Types::new();
    for &x in xs {
        if x != 0 {
            *f.entry(x).or_default() += 1
        }
    }
    f
}
fn same(a: &Types, b: &Types) -> usize {
    a.iter().map(|(k, &v)| v.min(*b.get(k).unwrap_or(&0))).sum()
}
fn tree(xs: &Types, ys: &Types, a: u64, b: u64, bit: usize) -> usize {
    let here = xs.get(&a).unwrap_or(&0).min(ys.get(&b).unwrap_or(&0));
    if a.is_power_of_two() {
        return *here;
    }
    let zero = (0..64)
        .filter(|i| i & bit == 0)
        .fold(0u64, |z, i| z | (1u64 << i));
    let child = |x, y| tree(xs, ys, x, y, 2 * bit);
    let left = child(a & zero, b & zero) + child(a & !zero, b & !zero);
    let right = child(a & zero, b & !zero) + child(a & !zero, b & zero);
    *here + left.max(right)
}
fn separate(blocks: &[(u64, u64)], x: u64, y: u64) -> Option<Vec<(u64, u64)>> {
    let mut cuts = Vec::new();
    for &(a, b) in blocks {
        if (a & x).count_ones() != (b & y).count_ones() {
            return None;
        }
        if a & x != 0 {
            cuts.push((a & x, b & y))
        }
        if a & !x != 0 {
            cuts.push((a & !x, b & !y))
        }
    }
    Some(cuts)
}
// Any remaining equal-sized pieces can be matched point by point.
fn whole(xs: &[(u64, usize)], ys: &Types, blocks: &[(u64, u64)], old: usize, best: &mut usize) {
    *best = (*best).max(old);
    if old + xs.iter().map(|p| p.1).sum::<usize>() <= *best {
        return;
    }
    let (x, m) = xs[0];
    for (&y, &n) in ys {
        if let Some(next) = separate(blocks, x, y) {
            whole(&xs[1..], ys, &next, old + m.min(n), best)
        }
    }
    whole(&xs[1..], ys, blocks, old, best)
}
fn size_score(a: &[u64], b: &[u64]) -> usize {
    let mut q = [0usize; 65];
    for &x in a {
        q[x.count_ones() as usize] += 1
    }
    let mut out = 0;
    for &x in b {
        let slot = x.count_ones() as usize;
        if slot > 0 && q[slot] > 0 {
            q[slot] -= 1;
            out += 1
        }
    }
    out
}
fn main() {
    let mut tables = Vec::new();
    let mut c = [0u16; 47];
    c[0] = 1;
    for d in 8..=12 {
        tables.push(
            (0..=6)
                .map(|_| vec![0u64; 1 << (d - 1)])
                .collect::<Vec<_>>(),
        )
    }
    for n in 0..(1 << 17) {
        let s = c.iter().map(|&x| x as u32).sum::<u32>();
        for (l, t) in tables.iter_mut().enumerate() {
            let d = l + 8;
            if n >= (1 << (d + 5)) || s.trailing_zeros() < (d as u32) {
                continue;
            }
            let key = n % t[0].len();
            let word = n / t[0].len();
            println!("1 {d} {key} {word} 0 {n}");
            for (w, drawers) in t.iter_mut().enumerate() {
                drawers[key] |= 1u64 << (word % (1 << w))
            }
        }
        for i in (1..47).rev() {
            c[i] = (c[i] + c[i - 1]) & 4095
        }
    }
    for (d, t) in tables.iter().enumerate() {
        for (w, xs) in t.iter().enumerate() {
            for (i, &x) in xs.iter().enumerate() {
                if x == 0 {
                    continue;
                }
                let v = x.trailing_zeros() as usize;
                let j = (0..=w)
                    .find(|&j| (0..1 << w).all(|i| (x >> i) & 1 == ((i % (1 << j) == v) as u64)))
                    .unwrap();
                println!("2 {} {w} {i} 0 {j} {v} {}", d + 8, x.count_ones())
            }
        }
    }
    for d in 0..5 {
        for e in d + 1..5 {
            for w in 0..=6 {
                let all = u64::MAX >> (64 - (1 << w));
                let (xs, ys) = (&tables[d][w], &tables[e][w]);
                let (a, b) = (freq(xs), freq(ys));
                let mut v: Vec<_> = a.iter().map(|(&k, &n)| (k, n)).collect();
                v.sort_by(|x, y| y.1.cmp(&x.1));
                let mut best = 0;
                whole(&v, &b, &[(all, all)], 0, &mut best);
                println!(
                    "3 {} {} {w} 0 {} {} {best} {}",
                    8 + d,
                    8 + e,
                    same(&a, &b),
                    tree(&a, &b, all, all, 1),
                    size_score(xs, ys)
                )
            }
        }
    }
    for w in 2..=6 {
        let (a, b) = (freq(&tables[1][w]), freq(&tables[3][w]));
        for p in 0usize..256 {
            let dest = |i: usize| (p >> (2 * i)) & 3;
            if (0..4).fold(0, |m, q| m | (1 << dest(q))) != 15 {
                continue;
            }
            for mask in 0..if w == 2 { 1 } else { 16 } {
                let mut sent = Types::new();
                let mut prefix = true;
                let mut out = vec![None; 2];
                for i in 0..4 {
                    let r = Some(dest(i) & 1);
                    if out[i & 1].is_some() && out[i & 1] != r {
                        prefix = false
                    }
                    out[i & 1] = r
                }
                for (&mut_x, &count) in &a {
                    let mut x = mut_x;
                    let mut moved = 0;
                    while x != 0 {
                        let i = x.trailing_zeros() as usize;
                        let flip = if mask & (1 << (i & 3)) != 0 { 4 } else { 0 };
                        let j = ((i & !3) | dest(i & 3)) ^ flip;
                        moved |= 1u64 << j;
                        x &= x - 1
                    }
                    sent.insert(moved, count);
                }
                println!("4 {w} {p} {mask} 0 {} {}", prefix as usize, same(&sent, &b));
            }
        }
    }
}

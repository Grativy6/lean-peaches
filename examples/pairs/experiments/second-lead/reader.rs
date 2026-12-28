//! Represent a rule by its essential leads and a tiny truth table.
//! Enumerate successful fours by intersecting precomputed pairs of trials.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
type N = usize;
const A: [N; 11] = [0, 240, 142, 109, 91, 183, 197, 153, 86, 234, 60];
const B: [N; 11] = [0, 240, 206, 61, 171, 87, 133, 217, 182, 26, 108];
const COUNT: N = 32640;
const WORDS: N = COUNT / 64;
fn child(root: N, c: N) -> N {
    let j = c / 2 - 1;
    if j >= root {
        j + 1
    } else {
        j
    }
}
fn answer(name: N, x: N) -> N {
    let root = name / 256;
    let branch = x >> root & 1;
    let c = if branch == 0 {
        name / 16 % 16
    } else {
        name % 16
    };
    if c < 2 {
        c
    } else {
        (x >> child(root, c) & 1) ^ (c & 1)
    }
}
fn tag(name: N) -> (N, N) {
    let (i, a, b) = (name / 256, name / 16 % 16, name % 16);
    let mut mask = if a != b { 1 << i } else { 0 };
    for c in [a, b] {
        if c >= 2 {
            mask |= 1 << child(i, c)
        }
    }
    let mut truth = 0;
    let mut code = 0;
    loop {
        let x = (0..8)
            .map(|j| ((code >> (mask & ((1usize << j) - 1)).count_ones()) & 1) << j)
            .sum();
        truth |= answer(name, x) << code;
        code += 1;
        if code == 1 << mask.count_ones() {
            break;
        }
    }
    (mask, truth)
}
fn signature(name: N, suite: &[N; 11]) -> N {
    suite
        .iter()
        .enumerate()
        .fold(0, |acc, (j, &x)| acc | (answer(name, x) << j))
}
fn pi(i: N, j: N) -> N {
    i * (511 - i) / 2 + j - i - 1
}
fn ones(b: u64) -> impl Iterator<Item = N> {
    let mut bits = b;
    std::iter::from_fn(move || {
        if bits == 0 {
            return None;
        }
        let j = bits.trailing_zeros() as usize;
        bits &= bits - 1;
        Some(j)
    })
}
fn record(
    out: &mut impl Write,
    s: N,
    suite: &[N; 11],
    free: N,
    menu: [(N, N); 3],
) -> io::Result<()> {
    let mut names = BTreeMap::new();
    for n in 0..2048 {
        names.entry(tag(n)).or_insert_with(Vec::new).push(n)
    }
    assert_eq!(names.len(), 1642);
    let mut classes = vec![vec![]; 2048];
    for reps in names.values() {
        classes[signature(reps[0], suite)].push(reps[0])
    }
    for v in &mut classes {
        v.sort()
    }
    for n in 0..2048 {
        let reps = &names[&tag(n)];
        let sig = signature(n, suite);
        let wt = (0..256).map(|x| answer(n, x)).sum::<N>();
        writeln!(
            out,
            "0 {s} {} {} {} 0 {} {} {sig} {} {} {wt}",
            n / 256,
            n / 16 % 16,
            n % 16,
            reps[0],
            reps.len(),
            classes[sig].len(),
            answer(n, free)
        )?
    }
    let mut groups = vec![];
    let mut small = vec![];
    for (w, f) in classes.iter().enumerate() {
        let mut allow = 0;
        for (k, &(u, v)) in menu.iter().enumerate() {
            let separate: BTreeSet<_> = f.iter().map(|&z| (answer(z, u), answer(z, v))).collect();
            if separate.len() == f.len() {
                allow |= 1 << k
            }
        }
        assert_ne!(allow, 0);
        let member = |j: N| f.get(j).copied().unwrap_or(2048);
        assert!(f.len() <= 3);
        writeln!(
            out,
            "1 {s} {w} 0 0 0 {} {} {} {} {allow} {}",
            f.len(),
            member(0),
            member(1),
            member(2),
            N::from(w.count_ones() % 3 == 2)
        )?;
        if w & 1 == 0 && f.len() == 2 {
            small.push(w)
        }
        if w & 1 == 0 && f.len() == 3 {
            groups.push(w)
        }
    }
    assert_eq!((small.len(), groups.len()), (192, 96));
    let sizes = small.len();
    small.append(&mut groups);
    let groups = small;
    let mut edges = vec![];
    let mut conflicts = vec![];
    for &sig in &groups {
        let u = &classes[sig];
        let mut refs = vec![];
        for (k, &v) in u.iter().enumerate() {
            for &w in &u[k + 1..] {
                refs.push(edges.len());
                edges.push((v, w))
            }
        }
        conflicts.push(refs)
    }
    assert_eq!(edges.len(), 480);
    let mut hits = [[0u64; 8]; 256];
    let mut total = [0usize; 256];
    for x in 0..256 {
        let mut count = [0, 0];
        for (j, m) in conflicts.iter().enumerate() {
            let mut split = false;
            for &e in m {
                let (u, v) = edges[e];
                if answer(u, x) != answer(v, x) {
                    hits[x][e / 64] |= 1u64 << (e % 64);
                    total[x] += 1;
                    split = true
                }
            }
            if split {
                count[N::from(j >= sizes)] += 1
            }
        }
        writeln!(
            out,
            "5 {s} {x} 0 0 0 {} {} {} {} {} {}",
            count[0],
            count[1],
            total[x],
            N::from(total[x] == 0),
            N::from(suite.contains(&x)),
            N::from(x == free)
        )?
    }
    let mut separates = vec![vec![0u64; WORDS]; 480];
    let mut all = vec![vec![0u64; WORDS]; 288];
    let mut plans = Vec::with_capacity(COUNT);
    for i in 0..256 {
        for j in i + 1..256 {
            let seq = pi(i, j);
            assert_eq!(seq, plans.len());
            plans.push((i, j));
            let mut joint = [0u64; 8];
            let mut hit = 0;
            for k in 0..8 {
                joint[k] = hits[i][k] | hits[j][k];
                hit += joint[k].count_ones() as N;
                for t in ones(joint[k]) {
                    separates[64 * k + t][seq / 64] |= 1u64 << (seq % 64)
                }
            }
            let mut resolved = [0, 0];
            for (n, group) in conflicts.iter().enumerate() {
                if group.iter().all(|&e| joint[e / 64] >> (e % 64) & 1 == 1) {
                    all[n][seq / 64] |= 1u64 << (seq % 64);
                    resolved[N::from(n >= sizes)] += 1
                }
            }
            writeln!(
                out,
                "2 {s} {i} {j} 0 0 {} {} {hit} {} {} {}",
                total[i],
                total[j],
                resolved[0],
                resolved[1],
                total[i] + total[j] - hit
            )?
        }
    }
    for m in 0usize..2048 {
        let mut bins = BTreeMap::new();
        for (id, &w) in groups.iter().enumerate() {
            bins.entry((w & m).min((!w) & m))
                .or_insert_with(Vec::new)
                .push(id)
        }
        let largest = bins.values().map(Vec::len).max().unwrap();
        let mut fail = 2048;
        for (k, xs) in &bins {
            if !(0..WORDS).any(|j| {
                let mut v = !0u64;
                for &x in xs {
                    v &= all[x][j];
                    if v == 0 {
                        return false;
                    }
                }
                true
            }) {
                fail = *k;
                break;
            }
        }
        writeln!(
            out,
            "3 {s} {m} 0 0 0 {} {} {largest} {} {fail} {}",
            m.count_ones(),
            bins.len(),
            N::from(fail == 2048),
            N::from((m + 1).is_power_of_two())
        )?
    }
    let fails = |i: N, j: N, k: N, l: N| {
        let (x, y) = (pi(i, j), pi(k, l));
        all.iter()
            .skip(sizes)
            .filter(|v| v[x / 64] >> (x % 64) & 1 == 0 && v[y / 64] >> (y % 64) & 1 == 0)
            .count()
    };
    let mut seen = 0;
    for &(i, j) in &plans {
        if j >= 254 || suite.contains(&i) || suite.contains(&j) {
            continue;
        }
        let start = pi(j + 1, j + 2);
        let remain = (0..480)
            .filter(|&k| (hits[i][k / 64] | hits[j][k / 64]) >> (k % 64) & 1 == 0)
            .collect::<Vec<_>>();
        for k in start / 64..WORDS {
            let mut possible = if k == start / 64 {
                (!0u64) << (start % 64)
            } else {
                !0u64
            };
            for &e in &remain {
                possible &= separates[e][k];
                if possible == 0 {
                    break;
                }
            }
            for bit in ones(possible) {
                let (z, w) = plans[64 * k + bit];
                let four = [i, j, z, w];
                let uses =
                    menu.map(|(a, b)| N::from(four.contains(&a)) + N::from(four.contains(&b)));
                seen += 1;
                writeln!(
                    out,
                    "4 {s} {i} {j} {z} {w} {} {} {} {} {} {}",
                    fails(i, j, z, w),
                    fails(i, z, j, w),
                    fails(i, w, j, z),
                    uses[0],
                    uses[1],
                    uses[2]
                )?
            }
        }
    }
    assert_eq!(seen, 16);
    Ok(())
}
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    record(&mut out, 0, &A, 35, [(15, 21), (58, 146), (164, 169)])?;
    record(&mut out, 1, &B, 99, [(38, 15), (194, 147), (255, 122)])?;
    out.flush()
}

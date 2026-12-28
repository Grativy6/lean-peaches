//! Find the observed reader by replay on the fourteen inputs. Verify on all 256.
//! Identify originals by essential inputs and local tables. Replay each plan,
//! checking every pair until its first different answer.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
type N = usize;
const PANEL: [N; 14] = [
    0, 21, 60, 86, 100, 142, 146, 153, 173, 183, 197, 200, 240, 254,
];
const BLACK: [N; 11] = [0, 240, 142, 109, 91, 183, 197, 153, 86, 234, 60];
const LIT: [N; 12] = [0, 240, 200, 164, 90, 54, 14, 254, 1, 241, 205, 91];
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
fn signature(name: N, suite: &[N]) -> N {
    suite
        .iter()
        .enumerate()
        .fold(0, |acc, (j, &x)| acc | (answer(name, x) << j))
}

fn leadset(s: N) -> Vec<N> {
    (0..8).filter(|&j| s >> j & 1 != 0).collect()
}
fn pin(x: N, i: N, b: N) -> N {
    (x & !(1 << i)) | (b << i)
}
fn pack(steps: &[N]) -> u64 {
    steps
        .iter()
        .enumerate()
        .map(|(j, &x)| (x as u64) << (8 * j))
        .sum()
}
fn pack2(steps: &[N]) -> (u64, u64) {
    let (l, r) = steps.split_at(steps.len().min(6));
    (pack(l), pack(r))
}
fn profile(w: N) -> (N, N, N) {
    let (active, small) = tag(w);
    let m = active.count_ones() as N;
    let weight = (small.count_ones() as N) << (8 - m);
    let style = if m == 2 && weight == 128 { 4 } else { m };
    (weight, active, style)
}
type Paths = BTreeMap<(N, N), Vec<N>>;
fn load() -> Paths {
    let mut paths = BTreeMap::new();
    for line in include_str!("strategies.txt").lines() {
        let mut row = line
            .split_ascii_whitespace()
            .map(|s| s.parse::<N>().unwrap());
        let k = row.next().unwrap();
        let id = row.next().unwrap();
        let sig = signature(id, &PANEL);
        let plan: Vec<N> = row.collect();
        assert!(plan.iter().all(|&x| x < 256));
        assert!(paths.insert((k, sig), plan).is_none());
    }
    assert_eq!(paths.len(), 340);
    paths
}

fn rotate(mut x: N, j: N) -> N {
    let first = x & 1;
    x >>= 1;
    let low = (1 << j) - 1;
    ((x & !low) << 1) | (x & low) | (first << j)
}
fn schedule(old: N, f: N, kind: N, support: N, plans: &Paths) -> (Vec<N>, Vec<N>) {
    if kind < 2 {
        let j = if kind == 0 {
            0
        } else {
            support.trailing_zeros() as N
        };
        let move_to = |x: N| rotate(x, j);
        let sig = PANEL
            .iter()
            .enumerate()
            .map(|(k, &x)| (answer(f, move_to(x)) ^ answer(old, 0)) << k)
            .sum();
        let fixed: &[N] = if kind == 0 { &BLACK } else { &LIT };
        return (
            fixed.iter().copied().map(move_to).collect(),
            plans[&(kind, sig)].iter().copied().map(move_to).collect(),
        );
    }
    if kind != 2 {
        return (vec![], vec![]);
    }
    // Force both possible exceptional stripes. Give each hidden lead
    // a different three-bit index relative to the first measurement.
    let rare = if profile(old).0 == 64 { 1 } else { 0 };
    let point = (0..256).find(|&x| answer(old, x) == rare).unwrap();
    let a = 1 << support.trailing_zeros();
    let wires = leadset(255 ^ support);
    let common = point ^ support;
    let mut fixed = vec![common];
    for bit in 0..3 {
        let mut x = common;
        for (i, &wire) in wires.iter().enumerate() {
            if (i + 1) >> bit & 1 != 0 {
                x |= 1 << wire;
            }
        }
        fixed.push(x);
    }
    let mut path = fixed.clone();
    fixed.push(point ^ a);
    fixed.push(point ^ a ^ (255 ^ support));
    if signature(f, &path) != signature(old, &path) {
        let first_same = answer(f, common) == answer(old, common);
        path.push(fixed[4 + N::from(first_same)]);
    }
    (fixed, path)
}

fn paired(old: N, all: &BTreeMap<N, N>, paths: &Paths, out: &mut impl Write) -> io::Result<()> {
    let (_, support, k) = profile(old);
    let mut previous = Vec::<(N, Vec<N>)>::new();
    let mut words = BTreeSet::new();
    let (mut count, mut unique, mut double, mut peak) = (0, 0, 0, 0);
    for (&f, &causes) in all {
        let n = causes.count_ones();
        count += n;
        peak = peak.max(n);
        if old != f {
            unique += N::from(n == 1);
            double += N::from(n == 2)
        }
        let mut any = 0;
        let mut every = 255;
        let mut difference = 0;
        let mut least = 256;
        for x in 0..256 {
            if answer(f, x) != answer(old, x) {
                any |= x;
                every &= x;
                difference += 1;
                least = least.min(x);
            }
        }
        writeln!(
            out,
            "2 {old} {f} 0 0 0 {causes} {difference} {least} {every} {} {n}",
            255 ^ any
        )?;
        for t in 0..16 {
            if causes >> t & 1 == 1 {
                writeln!(
                    out,
                    "1 {f} {} {} {old} 0 {} {difference} {least} {} {k} {n}",
                    t / 2,
                    t % 2,
                    signature(old, &PANEL),
                    N::from(f != old)
                )?;
            }
        }
        let (fixed, path) = schedule(old, f, k, support, paths);
        let trace = signature(f, &path);
        let sig = signature(f, &fixed);
        assert!(words.insert(sig));
        for (prev, queries) in &previous {
            let mut split = false;
            for (&x, &y) in path.iter().zip(queries) {
                assert_eq!(x, y);
                if answer(f, x) != answer(*prev, x) {
                    split = true;
                    break;
                }
            }
            assert!(split);
        }
        let (x, y) = pack2(&fixed);
        let (z, t) = pack2(&path);
        writeln!(
            out,
            "4 {old} {f} {k} {} {} {x} {y} {z} {t} {sig} {trace}",
            fixed.len(),
            path.len()
        )?;
        previous.push((f, path));
    }
    writeln!(
        out,
        "3 {old} {k} {support} 0 0 {} {count} {} {unique} {double} {peak}",
        all.len(),
        all[&old].count_ones()
    )
}
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let paths = load();
    let mut all = BTreeMap::<_, Vec<N>>::new();
    for name in 0..2048 {
        all.entry(tag(name)).or_default().push(name);
    }
    let mut lookup = BTreeMap::new();
    for group in all.values() {
        let id = group[0];
        let sig = signature(id, &PANEL);
        let (lights, active, k) = profile(id);
        assert!(lookup.insert(sig, id).is_none());
        for &name in group {
            writeln!(
                out,
                "0 {name} {} {} {} 0 {id} {} {sig} {lights} {active} {k}",
                name / 256,
                name / 16 % 16,
                name % 16,
                group.len()
            )?;
        }
    }
    let mut history = BTreeMap::<N, BTreeMap<N, N>>::new();
    for &id in lookup.values() {
        for t in 0..16 {
            let held = |x: N| answer(id, pin(x, t / 2, t % 2));
            let sig = PANEL
                .iter()
                .enumerate()
                .map(|(i, &x)| held(x) << i)
                .sum::<N>();
            let old = lookup[&sig];
            assert!((0..256).all(|x| held(x) == answer(old, x)));
            *history.entry(old).or_default().entry(id).or_default() |= 1 << t;
        }
    }
    for (&old, matches) in &history {
        paired(old, matches, &paths, &mut out)?
    }
    out.flush()
}

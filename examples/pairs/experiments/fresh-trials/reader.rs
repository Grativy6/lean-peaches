//! Identify a device by its essential inputs and reduced truth table.
//! Directly partition by surviving readings. Scan all translations.
use std::collections::BTreeMap;
use std::io::{self, Write};
type N = usize;
const A: [N; 11] = [0, 240, 142, 109, 91, 183, 197, 153, 86, 234, 60];
const B: [N; 11] = [0, 240, 206, 61, 171, 87, 133, 217, 182, 26, 108];
const BASE: [N; 14] = [
    0, 21, 60, 86, 100, 142, 146, 153, 173, 183, 197, 200, 240, 254,
];
const FULL: N = (1 << 14) - 1;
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

fn devices(out: &mut impl Write) -> io::Result<Vec<(N, N)>> {
    let mut groups: BTreeMap<_, Vec<N>> = BTreeMap::new();
    for name in 0..2048 {
        groups.entry(tag(name)).or_default().push(name);
    }
    let mut table = Vec::new();
    for (&(essential, truth), names) in &groups {
        let first = names[0];
        let high = (truth.count_ones() as N) << (8 - essential.count_ones());
        table.push((first, signature(first, &BASE)));
        for &name in names {
            writeln!(
                out,
                "0 {name} {} {} {} 0 {first} {} {} {} {} {high}",
                name / 256,
                name / 16 % 16,
                name % 16,
                names.len(),
                signature(name, &BASE),
                signature(name, &A),
                signature(name, &B)
            )?
        }
    }
    table.sort_unstable();
    Ok(table)
}

fn deletions(out: &mut impl Write, t: &[(N, N)]) -> io::Result<()> {
    let mut exact = vec![0usize; FULL + 1];
    for (ix, &(_, a)) in t.iter().enumerate() {
        for &(_, b) in &t[..ix] {
            exact[a ^ b] += 1
        }
    }
    // Count earlier readers in the same class as each incoming reader.
    let mut lost = vec![0usize; FULL + 1];
    let mut freq = vec![0usize; FULL + 1];
    for (m, a) in lost.iter_mut().enumerate() {
        freq.fill(0);
        for &(_, word) in t {
            let q = &mut freq[word & !m];
            *a += *q;
            *q += 1;
        }
    }
    for m in 0..=FULL {
        let single: N = (0..14)
            .filter(|&j| m >> j & 1 != 0)
            .map(|j| exact[1 << j])
            .sum();
        writeln!(
            out,
            "1 {m} 0 0 0 0 {} {} {} {} {} {single}",
            m.count_ones(),
            exact[m],
            lost[m],
            exact[FULL ^ m],
            lost[FULL ^ m]
        )?
    }
    Ok(())
}

fn repairs(out: &mut impl Write, t: &[(N, N)]) -> io::Result<()> {
    for (i, &x) in BASE.iter().enumerate() {
        for j in i + 1..=14 {
            let z = if j < 14 { BASE[j] } else { 256 };
            let stage = if j < 14 { 3 } else { 2 };
            let keep = FULL & !((1 << i) | (1 << j));
            let mut bins: BTreeMap<N, Vec<N>> = BTreeMap::new();
            let mut ties = Vec::new();
            for &(label, s) in t {
                let bin = bins.entry(s & keep).or_default();
                for &prev in bin.iter() {
                    ties.push((prev, label))
                }
                bin.push(label);
            }
            ties.sort_unstable();
            let mut pending = Vec::with_capacity(ties.len());
            for y in 0..256 {
                pending.clear();
                for &(a, b) in &ties {
                    if answer(a, y) == answer(b, y) {
                        pending.push((a, b))
                    }
                }
                let (a, b) = pending.first().copied().unwrap_or((2048, 2048));
                let mut good = 0;
                let mut low = 0;
                for p in 0..256 {
                    if pending.iter().all(|&(u, v)| answer(u, p) != answer(v, p)) {
                        if good == 0 {
                            low = p + 1
                        }
                        good += 1;
                    }
                }
                writeln!(
                    out,
                    "{stage} {i} {j} {y} {x} {z} {} {} {a} {b} {good} {low}",
                    ties.len(),
                    pending.len()
                )?
            }
        }
    }
    Ok(())
}

// Pack the three target sets in bits 0..10, 11..21 and 22..35.
fn permute(
    depth: N,
    panel: &mut [N; 14],
    destinations: N,
    marks: &[u64; 256],
    hits: &mut [Vec<N>; 3],
) {
    if depth == 8 {
        for translation in 0..256 {
            let mut m = 0u64;
            for &x in panel.iter() {
                m |= marks[x ^ translation]
            }
            hits[0][(m & 2047) as N] += 1;
            hits[1][((m >> 11) & 2047) as N] += 1;
            hits[2][(m >> 22) as N] += 1;
        }
        return;
    }
    for i in 0..8 {
        if destinations >> i & 1 == 0 {
            continue;
        }
        let mut next = *panel;
        for (out, x) in next.iter_mut().zip(BASE) {
            *out |= (x >> depth & 1) << i;
        }
        permute(depth + 1, &mut next, destinations ^ (1 << i), marks, hits);
    }
}

fn matches(out: &mut impl Write) -> io::Result<()> {
    let mut marks = [0u64; 256];
    for (ix, x) in A.into_iter().chain(B).chain(BASE).enumerate() {
        marks[x] |= 1u64 << ix
    }
    let mut hits = [vec![0; 2048], vec![0; 2048], vec![0; FULL + 1]];
    permute(0, &mut [0; 14], 255, &marks, &mut hits);
    let fixed = hits[2][FULL];
    for (s, exc) in hits.iter().enumerate() {
        let mut count = vec![0usize; exc.len()];
        let mut best = vec![0u32; exc.len()];
        for (m, &n) in exc.iter().enumerate() {
            if n == 0 {
                continue;
            }
            assert_eq!(n % fixed, 0);
            let mut sub = m;
            loop {
                count[sub] += n / fixed;
                best[sub] = best[sub].max(m.count_ones());
                if sub == 0 {
                    break;
                }
                sub = (sub - 1) & m
            }
        }
        for (m, &n) in exc.iter().enumerate() {
            writeln!(
                out,
                "4 {s} {m} 0 0 0 {} {n} {} {} {} {}",
                m.count_ones(),
                n / fixed,
                count[m],
                best[m],
                usize::from(count[m] != 0)
            )?
        }
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let t = devices(&mut out)?;
    deletions(&mut out, &t)?;
    repairs(&mut out, &t)?;
    matches(&mut out)?;
    out.flush()
}

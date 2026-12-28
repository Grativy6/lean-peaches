//! Identify rules on essential inputs only. Test every received word against
//! a clean table. Compute fixed demands directly from distances between rules.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
type N = usize;
const A: [N; 18] = [
    0, 21, 60, 86, 100, 142, 146, 153, 173, 183, 197, 200, 240, 254, 3, 42, 51, 227,
];
const B: [N; 18] = [
    0, 21, 60, 86, 100, 142, 146, 153, 173, 183, 197, 200, 240, 254, 27, 79, 83, 121,
];
const FIVE: [N; 5] = [13, 81, 121, 148, 223];
const SIX: [N; 6] = [13, 81, 121, 148, 223, 91];
const NONE: N = 2048;
const SIZE: N = 1 << 18;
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

fn transform(x: N) -> N {
    [1, 7, 0, 5, 3, 6, 4, 2]
        .iter()
        .enumerate()
        .fold(86, |m, (i, b)| m ^ ((x >> b & 1) << i))
}

fn devices(out: &mut impl Write) -> io::Result<Vec<(N, N)>> {
    let mut classes: BTreeMap<_, Vec<N>> = BTreeMap::new();
    let mut second = BTreeMap::new();
    for i in 0..2048 {
        classes.entry(tag(i)).or_default().push(i)
    }
    let mut table = Vec::new();
    for names in classes.values() {
        let id = names[0];
        table.push((id, signature(id, &A)));
        assert!(second.insert(signature(id, &B), id).is_none());
    }
    let reverse_tests = B.map(|y| (0..256).find(|&x| transform(x) == y).unwrap());
    assert!(reverse_tests.iter().all(|x| A.contains(x)));
    for &(id, sig) in &table {
        let image = signature(id, &reverse_tests);
        let other = second[&image];
        assert!((0..256).all(|x| answer(id, x) == answer(other, transform(x))));
        let group = &classes[&tag(id)];
        for &name in group {
            writeln!(
                out,
                "0 {name} {} {} {} 0 {id} {} {sig} {} {other} {image}",
                name / 256,
                name / 16 % 16,
                name % 16,
                group.len(),
                signature(name, &SIX)
            )?;
        }
    }
    table.sort_unstable();
    Ok(table)
}

fn split(ids: &[N], x: N) -> N {
    ids.iter()
        .enumerate()
        .map(|(i, &label)| answer(label, x) << i)
        .sum()
}
fn unique_pairs(a: N, b: N, n: N) -> bool {
    let mut seen = 0;
    for i in 0..n {
        let key = ((a >> i & 1) << 1) | (b >> i & 1);
        if seen >> key & 1 == 1 {
            return false;
        }
        seen |= 1 << key;
    }
    true
}
fn options(out: &mut impl Write, t: N, where_bad: N, ids: &[N]) -> io::Result<()> {
    let n = ids.len();
    let mut patterns = 0;
    let mut unordered = 0usize;
    let mut singles = false;
    for x in 0..256 {
        if A.contains(&x) {
            continue;
        }
        let code = split(ids, x);
        let opposite = ((1 << n) - 1) ^ code;
        patterns |= 1usize << code;
        unordered |= 1 << code.min(opposite);
        if code != 0 && opposite != 0 {
            singles = true
        }
    }
    let mut firsts = 0;
    // Try both continuations for each first choice on the actual group.
    for (i, &x) in FIVE.iter().enumerate() {
        let mut ok = true;
        for branch in [0, 1] {
            let side = ids
                .iter()
                .copied()
                .filter(|&u| answer(u, x) == branch)
                .collect::<Vec<_>>();
            if !FIVE
                .iter()
                .any(|&v| unique_pairs(0, split(&side, v), side.len()))
            {
                ok = false;
            }
        }
        if ok {
            firsts |= 1 << i;
        }
    }
    let mut ready = 0;
    let mut index = 0;
    for i in 0..6 {
        for j in i + 1..6 {
            if unique_pairs(split(ids, SIX[i]), split(ids, SIX[j]), n) {
                ready |= 1 << index;
            }
            index += 1;
        }
    }
    // Each original position is either constant or isolates a single name.
    let counts = A.map(|x| split(ids, x).count_ones() as N);
    assert!(counts.iter().all(|&q| q.min(n - q) <= 1));
    assert_eq!(counts.iter().filter(|&&q| q != 0 && q != n).count(), n);
    assert!(ready != 0 && singles);
    let cost = if n == 2 { 1 } else { 2 };
    writeln!(
        out,
        "2 {t} {where_bad} 0 0 0 {} {cost} {firsts} {ready} {patterns} {}",
        n - 1,
        unordered.count_ones()
    )
}

fn reports(out: &mut impl Write, table: &[(N, N)]) -> io::Result<Vec<(N, [N; 4])>> {
    let mut lookup = vec![NONE; SIZE];
    for &(id, sig) in table {
        assert_eq!(lookup[sig], NONE);
        lookup[sig] = id;
    }
    let mut big = Vec::new();
    for t in 0..SIZE {
        let mut group = [NONE; 4];
        let mut pos = 0;
        let mut n = 0;
        let matching = lookup[t] != NONE;
        if matching {
            group[0] = lookup[t];
            n = 1;
        }
        for i in 0..18 {
            let v = lookup[t ^ (1 << i)];
            if v != NONE {
                assert!(!matching);
                group[n] = v;
                n += 1;
                pos |= 1 << i;
            }
        }
        if n == 0 {
            continue;
        }
        group.sort_unstable();
        let [a, b, c, d] = group;
        writeln!(
            out,
            "1 {t} 0 0 0 0 {n} {} {a} {b} {c} {d}",
            N::from(matching)
        )?;
        if n > 1 {
            options(out, t, pos, &group[..n])?;
        }
        if n == 4 {
            big.push((t, group))
        }
    }
    Ok(big)
}

type Bits = [u64; 4];
fn mark(q: &mut Bits, i: N) {
    q[i / 64] |= 1u64 << (i % 64);
}
fn demands(out: &mut impl Write, table: &[(N, N)]) -> io::Result<Vec<Bits>> {
    let mut gaps = BTreeSet::new();
    for (r, &(u, s)) in table.iter().enumerate() {
        for &(v, t) in &table[r + 1..] {
            let diff = s ^ t;
            assert!(diff.count_ones() >= 2);
            if diff.count_ones() != 2 {
                continue;
            }
            let i = diff.trailing_zeros() as N;
            let j = (diff & (diff - 1)).trailing_zeros() as N;
            let a = s ^ (1 << i);
            let b = s ^ (1 << j);
            let mut g = [0; 4];
            let mut n = 0;
            let mut low = 256;
            for x in 0..256 {
                if answer(u, x) != answer(v, x) {
                    mark(&mut g, x);
                    n += 1;
                    low = low.min(x);
                }
            }
            writeln!(
                out,
                "3 {u} {v} {i} {j} 0 {} {} {n} {low} {} {}",
                a.min(b),
                a.max(b),
                signature(u, &FIVE) ^ signature(v, &FIVE),
                signature(u, &SIX) ^ signature(v, &SIX)
            )?;
            gaps.insert(g);
        }
    }
    Ok(gaps.into_iter().collect())
}
fn record(out: &mut impl Write, big: &[(N, [N; 4])], bank: [N; 5]) -> io::Result<()> {
    let (mut bad_a, mut bad_b, mut witness_a, mut witness_b, mut score) = (0, 0, SIZE, SIZE, 0);
    let [a, b, c, d, e] = bank;
    for (t, ids) in big {
        let cuts = bank.map(|x| {
            let v = split(ids, x);
            v.min(v ^ 15)
        });
        let [h, i, j, k, l] = cuts;
        let mut count = 0;
        for (s, &first) in cuts.iter().enumerate() {
            if first.count_ones() == 2 && !cuts[..s].contains(&first) {
                count += 1
            }
        }
        let alone = cuts.iter().any(|&x| x.count_ones() == 2);
        let both = cuts
            .iter()
            .any(|&x| cuts.iter().any(|&y| unique_pairs(x, y, 4)));
        if !alone {
            bad_a += 1;
            witness_a = witness_a.min(*t);
        }
        if !both {
            bad_b += 1;
            witness_b = witness_b.min(*t);
        }
        score += count;
        writeln!(
            out,
            "5 {t} {a} {b} {c} {} {count} {h} {i} {j} {k} {l}",
            256 * d + e
        )?;
    }
    let old = bank.iter().filter(|x| A.contains(x)).count();
    writeln!(
        out,
        "4 {a} {b} {c} {d} {e} {bad_a} {bad_b} {witness_a} {witness_b} {score} {old}"
    )
}

#[inline(always)]
fn meet(x: Bits, y: Bits) -> Bits {
    [x[0] & y[0], x[1] & y[1], x[2] & y[2], x[3] & y[3]]
}
#[inline(always)]
fn empty(x: Bits) -> bool {
    x[0] | x[1] | x[2] | x[3] == 0
}

fn search(out: &mut impl Write, gaps: &mut [Bits], big: &[(N, [N; 4])]) -> io::Result<()> {
    assert!(gaps.len() <= 256);
    gaps.sort_by_key(|g| g.iter().map(|v| v.count_ones()).sum::<u32>());
    let mut missing = [[0; 4]; 256];
    for (k, g) in gaps.iter().enumerate() {
        for x in 0..256 {
            if g[x / 64] >> (x % 64) & 1 == 0 {
                mark(&mut missing[x], k)
            }
        }
    }
    let mut from = [[0; 4]; 257];
    for u in (0..256).rev() {
        from[u] = from[u + 1];
        mark(&mut from[u], u);
    }
    // Choose four in increasing order. Intersect the outstanding demands
    // with the set of possible fifth choices strictly beyond the fourth.
    for a in 0..252 {
        for b in a + 1..253 {
            let r = meet(missing[a], missing[b]);
            for c in b + 1..254 {
                let q = meet(r, missing[c]);
                'four: for d in c + 1..255 {
                    let mut options = from[d + 1];
                    let req = meet(q, missing[d]);
                    for block in 0..4 {
                        let mut bits = req[block];
                        while bits != 0 {
                            let index = 64 * block + bits.trailing_zeros() as N;
                            options = meet(options, gaps[index]);
                            if empty(options) {
                                continue 'four;
                            }
                            bits &= bits - 1;
                        }
                    }
                    for (block, &word) in options.iter().enumerate() {
                        let mut bits = word;
                        while bits != 0 {
                            let e = block * 64 + bits.trailing_zeros() as N;
                            record(out, big, [a, b, c, d, e])?;
                            bits &= bits - 1;
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let table = devices(&mut out)?;
    let big = reports(&mut out, &table)?;
    let mut gaps = demands(&mut out, &table)?;
    search(&mut out, &mut gaps, &big)?;
    out.flush()
}

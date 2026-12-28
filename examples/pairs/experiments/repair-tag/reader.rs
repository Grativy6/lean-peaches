//! Direct wire readings. Partition candidate pairs by identical observations,
//! use parity unions and test all permitted next questions on that group.
use std::collections::{BTreeMap, HashMap};
use std::io::{self, Write};
type N = usize;
type Edge = (N, N);
const OLD: [N; 14] = [
    0, 21, 60, 86, 100, 142, 146, 153, 173, 183, 197, 200, 240, 254,
];
const COMMON: [N; 6] = [0, 255, 204, 51, 240, 15];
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

fn scan(xs: &[N], f: impl Fn(N) -> N) -> N {
    xs.iter().enumerate().map(|(i, &x)| f(x) << i).sum()
}
fn request(t: N, twin: bool) -> N {
    let (i, a) = (t / 2, t % 2);
    let mut x = 0;
    for j in 0..8 {
        let high = if !twin {
            j <= i
        } else if i / 2 == j / 2 {
            true
        } else if i / 2 > j / 2 {
            j % 2 == 0
        } else {
            j % 2 == 1
        };
        x |= ((high as N) ^ a) << j;
    }
    x
}
fn fixed(t: N, w: N) -> N {
    let parity = |j: N| ((w >> j) ^ (w >> (j + 1))) & 1;
    let pos = if parity(2) != parity(0) {
        1
    } else if parity(4) != parity(0) {
        2
    } else {
        0
    };
    t >> (1 + pos) & 1
}
fn prefix(id: N) -> (N, Vec<N>) {
    let base = answer(id, 0);
    let mut tests = vec![0, 255];
    if answer(id, 255) == base {
        return (8, tests);
    }
    let (mut lo, mut hi) = (0, 8);
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        let x = (1 << mid) - 1;
        tests.push(x);
        if answer(id, x) == base {
            lo = mid
        } else {
            hi = mid
        }
    }
    (lo, tests)
}
fn histories(out: &mut impl Write) -> io::Result<()> {
    let mut by = BTreeMap::new();
    for n in 0..2048 {
        let s = scan(&OLD, |x| answer(n, x));
        let id = *by.entry(s).or_insert(n);
        assert!((0..256).all(|x| answer(n, x) == answer(id, x)));
    }
    assert_eq!(by.len(), 1642);
    for (&s, &id) in &by {
        let w = scan(&COMMON, |x| answer(id, x));
        let (d, seq) = prefix(id);
        let mut notes = BTreeMap::new();
        for t in 0..16 {
            let (i, a) = (t / 2, t % 2);
            let held = |x: N| answer(id, (x & !(1 << i)) | (a << i));
            let old = scan(&OLD, held);
            let used = by[&old];
            assert!((0..256).all(|x| held(x) == answer(used, x)));
            if old == s {
                continue;
            }
            let x = request(t, false);
            let y = request(t, true);
            let u = answer(id, x);
            let v = answer(id, y) ^ (i % 2);
            let h = fixed(t, w);
            let b = if d == 8 { a } else { N::from(i == d) };
            writeln!(out, "0 {id} {used} {t} 0 0 {x} {u} {y} {v} {h} {b}")?;
            let bits = u + 2 * v + 4 * h + 8 * b;
            if let Some((prev, ps)) = notes.insert(old, (t, bits)) {
                assert_eq!(ps ^ bits, 15);
                let c = answer(used, 0);
                assert!((0..256).all(|l| answer(used, l) == c));
                writeln!(
                    out,
                    "1 {prev} {t} {c} 0 0 {w} {d} {} {} {ps} {bits}",
                    seq.len(),
                    scan(&seq, |x| answer(id, x))
                )?;
            }
        }
    }
    Ok(())
}

fn fragments(out: &mut impl Write) -> io::Result<()> {
    for k in 0usize..256 {
        let at = |u: N, j: N| k >> (2 * u + j) & 1;
        let (mut left, mut right, mut off) = (0, 0, 0);
        for i in 0..4 {
            let (a, b) = (i / 2, i % 2);
            if at(i, a) == b {
                off |= 1 << i;
            }
            left |= ((a ^ at(a, 0)) & (b ^ at(a, 1))) << i;
            right |= ((a ^ at(b + 2, 0)) & (b ^ at(b + 2, 1))) << i;
        }
        let mut valid = 0usize;
        for z in 0..16 {
            let mut m = left ^ right;
            for (i, flip) in [3, 12, 5, 10].iter().enumerate() {
                if z >> i & 1 == 1 {
                    m ^= flip;
                }
            }
            if m == 15 {
                valid |= 1 << z;
            }
        }
        writeln!(
            out,
            "2 {k} 0 0 0 0 {left} {right} {valid} {off} {} {}",
            valid.count_ones(),
            valid & 1
        )?;
    }
    Ok(())
}

struct Paint {
    sets: [N; 16],
}
impl Paint {
    fn new() -> Self {
        Self {
            sets: std::array::from_fn(|i| 2 * i),
        }
    }
    // Quotient by 2 names the component. The low bit is its side.
    fn add(&mut self, a: N, b: N) -> bool {
        let (x, y) = (self.sets[a], self.sets[b]);
        if x / 2 == y / 2 {
            return x != y;
        }
        for z in &mut self.sets {
            if *z / 2 == x / 2 {
                *z ^= x ^ y ^ 1
            }
        }
        true
    }
}
fn edges(n: N) -> Vec<Edge> {
    let mut all = Vec::new();
    for i in 0..2 * n {
        for j in i + 1..2 * n {
            if i / 2 != j / 2 {
                all.push((i, j))
            }
        }
    }
    all
}
fn lamp(u: N, v: N, x: N) -> N {
    ((x >> (u / 2) ^ u) & 1) & ((x >> (v / 2) ^ v) & 1)
}

fn summary(iter: impl Iterator<Item = (N, Edge)>) -> (N, N, N, N, N) {
    let mut groups: HashMap<N, (N, Paint, bool)> = HashMap::new();
    for (sig, (a, b)) in iter {
        let r = groups.entry(sig).or_insert_with(|| (0, Paint::new(), true));
        r.0 += 1;
        r.2 = r.2 && r.1.add(a, b);
    }
    let (mut bad, mut min, mut max, mut squares) = (0, 16384, 0, 0);
    for (&k, (v, _, ok)) in &groups {
        if !ok {
            bad += 1;
            min = min.min(k)
        }
        max = max.max(*v);
        squares += v * v;
    }
    (groups.len(), bad, min, max, squares)
}
fn triple(u: N, v: N, w: N, m: N) -> Option<(N, N)> {
    // On each trial exactly two lit notes would separate the pair lamps.
    // Mark all choices of held values ruled out by that trial.
    let mut possible = 255u16;
    for t in 0..m {
        let row = (u >> t & 1) + 2 * (v >> t & 1) + 4 * (w >> t & 1);
        possible &= !((1 << (row ^ 3)) | (1 << (row ^ 5)) | (1 << (row ^ 6)));
    }
    if possible == 0 {
        return None;
    }
    let b = possible.trailing_zeros() as N;
    let all = (1 << m) - 1;
    Some((b, (u ^ (all * (b & 1))) & (v ^ (all * (b >> 1 & 1)))))
}
fn enumerate(out: &mut impl Write, m: N, stack: &mut Vec<N>, sets: &[Vec<Edge>]) -> io::Result<()> {
    let n = stack.len();
    if m == 5 && n == 5 {
        let mut hits = Vec::new();
        for i in 0..5 {
            for j in i + 1..5 {
                for k in j + 1..5 {
                    if let Some((q, t)) = triple(stack[i], stack[j], stack[k], 5) {
                        hits.push((i, j, k, q, t));
                    }
                }
            }
        }
        let (i, j, k, q, t) = hits[0];
        writeln!(
            out,
            "3 {} {} {} {} {} {i} {j} {k} {q} {t} {}",
            stack[0],
            stack[1],
            stack[2],
            stack[3],
            stack[4],
            hits.len()
        )?;
        return Ok(());
    }
    if m == 6 && n >= 2 {
        let packed: N = stack.iter().rev().fold(0, |v, &x| (v << 5) | x);
        let rows: Vec<N> = (0..6)
            .map(|t| stack.iter().rev().fold(0, |v, &x| (v << 1) | (x >> t & 1)))
            .collect();
        let unique = 1 + stack.windows(2).filter(|r| r[0] != r[1]).count();
        let (ng, bad, _, peak, sq) = summary(sets[n].iter().map(|&(a, b)| {
            let w = scan(&rows, |x| lamp(a, b, x));
            (w.min(w ^ 63), (a, b))
        }));
        writeln!(
            out,
            "4 {n} {packed} 0 0 0 {unique} {ng} {bad} {peak} {sq} {}",
            stack.iter().map(|x| x.count_ones()).sum::<u32>()
        )?;
        if n == 8 {
            return Ok(());
        }
    }
    'outer: for i in stack.last().copied().unwrap_or(0)..1 << (m - 1) {
        if m == 6 {
            for j in 0..n {
                for k in 0..j {
                    if triple(stack[j], stack[k], i, m).is_some() {
                        continue 'outer;
                    }
                }
            }
        }
        stack.push(i);
        enumerate(out, m, stack, sets)?;
        stack.pop();
    }
    Ok(())
}

fn archived(out: &mut impl Write, ties: &[Edge]) -> io::Result<()> {
    let obs: Vec<N> = ties
        .iter()
        .map(|&(a, b)| scan(&OLD, |x| lamp(a, b, x)))
        .collect();
    for m in 0usize..16384 {
        let (n, bad, low, max, _) = summary(
            ties.iter()
                .zip(&obs)
                .map(|(&e, &s)| ((s & m).min(!s & m), e)),
        );
        writeln!(
            out,
            "5 {m} 0 0 0 0 {} {n} {bad} {low} {max} {}",
            m.count_ones(),
            N::from(bad == 0)
        )?;
    }
    Ok(())
}

struct Follow<'a> {
    edges: &'a [Edge],
    split: [u128; 14],
    memo: HashMap<(u128, N), bool>,
}
impl Follow<'_> {
    fn can(&mut self, s: u128, d: N) -> bool {
        if let Some(&v) = self.memo.get(&(s, d)) {
            return v;
        }
        let mut left = s;
        let mut color = Paint::new();
        let mut ok = true;
        while left != 0 {
            let (a, b) = self.edges[left.trailing_zeros() as N];
            left &= left - 1;
            if !color.add(a, b) {
                ok = false;
                break;
            }
        }
        if !ok && d > 0 {
            for j in (0..14).rev() {
                let x = self.split[j] & s;
                if x == s || x == 0 {
                    continue;
                }
                if self.can(x, d - 1) && self.can(s ^ x, d - 1) {
                    ok = true;
                    break;
                }
            }
        }
        self.memo.insert((s, d), ok);
        ok
    }
    fn seconds(&mut self, total: N) -> N {
        let mut word = 0;
        for i in 0..14 {
            let set = self.split[i];
            if self.can(set, total - 2) && self.can(((1u128 << 112) - 1) ^ set, total - 2) {
                word |= 1 << i
            }
        }
        word
    }
}
fn choices(out: &mut impl Write, ties: &[Edge]) -> io::Result<()> {
    for (i, &x) in OLD.iter().enumerate() {
        // For either first observed bit, each edge retains exactly one
        // polarity. Later partitions only depend on differences from it.
        let mut cuts = [0; 14];
        for (r, &(a, b)) in ties.iter().enumerate() {
            for (j, &y) in OLD.iter().enumerate() {
                if lamp(a, b, x) != lamp(a, b, y) {
                    cuts[j] |= 1u128 << r;
                }
            }
        }
        let mut f = Follow {
            edges: ties,
            split: cuts,
            memo: HashMap::new(),
        };
        let low = f.seconds(5);
        let high = f.seconds(6);
        for v in 0..2 {
            writeln!(
                out,
                "6 {i} {v} 0 0 0 {x} 112 {low} {high} {} {}",
                low.count_ones(),
                high.count_ones()
            )?;
        }
    }
    Ok(())
}

fn ring(out: &mut impl Write, ties: &[Edge]) -> io::Result<()> {
    for m in 0usize..1024 {
        let mut n = 0;
        let mut zero = 0;
        let (ng, fails, _, _, _) = summary(ties.iter().filter_map(|&(u, v)| {
            if m >> u & 1 == 0 || m >> v & 1 == 0 {
                return None;
            }
            let w = scan(&[0, 3, 6, 12, 24, 17], |x| lamp(u, v, x));
            let k = w.min(w ^ 63);
            n += 1;
            if k == 0 {
                zero += 1
            }
            Some((k, (u, v)))
        }));
        writeln!(
            out,
            "7 {m} 0 0 0 0 {} {n} {ng} {zero} {fails} {}",
            m.count_ones(),
            N::from(fails == 0)
        )?;
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    histories(&mut out)?;
    fragments(&mut out)?;
    let sets: Vec<_> = (0..=8).map(edges).collect();
    for n in [5, 6] {
        enumerate(&mut out, n, &mut vec![], &sets)?
    }
    archived(&mut out, &sets[8])?;
    choices(&mut out, &sets[8])?;
    ring(&mut out, &sets[5])?;
    out.flush()
}

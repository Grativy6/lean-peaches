//! Forwards from each source row, emit possible messages. To separate a subset,
//! hit the unequal-target pair differences. Tabulate adaptive depth bottom up.
use std::io::{self, Write};
const V: [usize; 10] = [5, 7, 9, 11, 13, 15, 17, 19, 23, 90];
const K: [usize; 10] = [2, 3, 4, 5, 6, 7, 8, 9, 3, 2];
const N: usize = 2187;
fn send(
    table: &mut [[usize; 8]],
    known: &mut [usize],
    x: usize,
    i: usize,
    f: usize,
    t: usize,
    e: usize,
) {
    if i == 7 {
        known[f] = 7 - e;
        for cell in &mut table[f][t..=7 - e] {
            *cell |= 1 << x
        }
        return;
    }
    let v = (V[x] >> (6 - i)) & 1;
    send(table, known, x, i + 1, 3 * f + v, t, e);
    send(table, known, x, i + 1, 3 * f + 1 - v, t + 1, e);
    send(table, known, x, i + 1, 3 * f + 2, t, e + 1);
}
#[derive(Default, Clone, Copy)]
struct Cost {
    batch: u32,
    depth: u32,
    first: u32,
    pair: u32,
    flex: u32,
}
fn solve(target: [usize; 10]) -> [Cost; 1024] {
    let mut costs = [Cost::default(); 1024];
    let mut cols = [0usize; 7];
    for (i, c) in cols.iter_mut().enumerate() {
        for (idx, x) in V.iter().enumerate() {
            *c |= ((*x >> i) & 1) << idx
        }
    }
    for m in 0..1024 {
        let mut avoid = Vec::new();
        for i in 0..10 {
            if m >> i & 1 == 0 {
                continue;
            }
            for j in 0..i {
                if m >> j & 1 == 1 && target[i] != target[j] {
                    avoid.push(V[i] ^ V[j])
                }
            }
        }
        let mut opt = Cost::default();
        if !avoid.is_empty() {
            opt.batch = (1usize..128)
                .filter(|q| avoid.iter().all(|d| *q & *d != 0))
                .map(usize::count_ones)
                .min()
                .unwrap();
            opt.depth = 8;
            for c in cols {
                if m & c != 0 && m & !c != 0 {
                    opt.depth = opt
                        .depth
                        .min(1 + costs[m & c].depth.max(costs[m & !c].depth))
                }
            }
        }
        costs[m] = opt;
        let mut p = 0;
        for (i, c) in cols.iter().enumerate() {
            if costs[m & c].batch.max(costs[m & !c].batch) <= 2 {
                opt.first |= 1 << i
            }
            if costs[m & c].depth.max(costs[m & !c].depth) <= 2 {
                opt.flex |= 1 << i
            }
            for d in cols.iter().skip(i + 1) {
                if [m & c & d, m & c & !d, m & !c & d, m & !c & !d]
                    .iter()
                    .all(|w| costs[*w].batch <= 1)
                {
                    opt.pair |= 1 << p
                }
                p += 1
            }
        }
        costs[m] = opt;
    }
    costs
}
fn main() -> io::Result<()> {
    let mut table = vec![[0usize; 8]; N];
    let mut known = vec![0usize; N];
    for x in 0..10 {
        send(&mut table, &mut known, x, 0, 0, 0, 0)
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    for (r, target) in [K, V].iter().enumerate() {
        let costs = solve(*target);
        let mut put = |k: usize, f: usize, t: usize, m: usize| -> io::Result<()> {
            let c = costs[m];
            writeln!(
                out,
                "{k} {r} {f} {t} {m} {} {} {} {} {}",
                c.batch, c.depth, c.first, c.pair, c.flex
            )
        };
        for (f, row) in table.iter().enumerate() {
            for (t, m) in row.iter().enumerate().take(known[f] + 1) {
                put(0, f, t, *m)?
            }
        }
        for m in 0..1024 {
            put(1, m, 0, m)?
        }
    }
    out.flush()
}

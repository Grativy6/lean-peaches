//! Connected components of the sampled view graph determine whether
//! every two-pair comparison can transfer. This can be tested without
//! enumerating arbitrary Boolean functions on eight bits.
use std::io::{self, Write};
type N = usize;
const CASES: [[N; 11]; 2] = [
    [0, 240, 142, 109, 91, 183, 197, 153, 86, 234, 60],
    [0, 240, 206, 61, 171, 87, 133, 217, 182, 26, 108],
];
fn reading(x: N, i: N, j: N, t: N) -> N {
    (t >> (((x >> i) & 1) + 2 * ((x >> j) & 1))) & 1
}
fn number(i: N, j: N, t: N) -> N {
    16 * (8 * i + j) + t
}
fn name(i: N, j: N, t: N) -> N {
    match t {
        0 | 15 => number(0, 1, t),
        5 | 10 => {
            if i == 0 {
                number(0, 1, t)
            } else {
                number(0, i, if t == 10 { 12 } else { 3 })
            }
        }
        3 | 12 => number(0, j, t),
        _ => number(i, j, t),
    }
}
#[derive(Clone)]
struct Rule {
    id: N,
    sig: [N; 2],
    word: [u64; 4],
}
fn tables(out: &mut impl Write) -> io::Result<()> {
    let mut rules = vec![];
    for i in 0..8 {
        for j in i + 1..8 {
            for t in 0..16 {
                let id = name(i, j, t);
                let sig = CASES.map(|xs| {
                    xs.iter()
                        .enumerate()
                        .fold(0, |u, (k, &x)| u | (reading(x, i, j, t) << k))
                });
                let weight = t.count_ones() * 64;
                writeln!(
                    out,
                    "0 {i} {j} {t} 0 0 {id} {weight} {} {} {} {}",
                    sig[0],
                    sig[1],
                    sig[0] & 63,
                    sig[1] & 63
                )?;
                if id == number(i, j, t) {
                    let word = std::array::from_fn(|b| {
                        (0..64).fold(0u64, |v, k| {
                            v | ((reading(64 * b + k, i, j, t) as u64) << k)
                        })
                    });
                    rules.push(Rule { id, sig, word })
                }
            }
        }
    }
    assert_eq!(rules.len(), 298);
    for (p, a) in rules.iter().enumerate() {
        for b in &rules[p + 1..] {
            let (mut diff, mut first) = (0, 256);
            for w in 0..4 {
                let d = a.word[w] ^ b.word[w];
                diff += d.count_ones();
                if d != 0 {
                    first = first.min(64 * w + d.trailing_zeros() as N)
                }
            }
            let x = a.sig[0] ^ b.sig[0];
            let y = a.sig[1] ^ b.sig[1];
            assert!(diff > 0 && x != 0 && y != 0);
            writeln!(
                out,
                "1 {} {} 0 0 0 {diff} {first} {x} {y} {} {}",
                a.id,
                b.id,
                x.trailing_zeros() + 1,
                y.trailing_zeros() + 1
            )?
        }
    }
    for s in 0..2 {
        for m in 0usize..2048 {
            let mut hist = [0usize; 2048];
            let (mut groups, mut high, mut miss, mut ties) = (0, 0, 0, 0);
            for a in &rules {
                let w = a.sig[s] & m;
                ties += hist[w];
                if hist[w] == 0 {
                    groups += 1
                }
                hist[w] += 1;
                high = high.max(hist[w]);
                if w == 0 || w == m {
                    miss += 1
                }
            }
            writeln!(
                out,
                "2 {s} {m} 0 0 0 {} {} {ties} {groups} {high} {}",
                m.count_ones(),
                miss - 2,
                N::from(miss == 2)
            )?
        }
    }
    Ok(())
}
// For two views, use four vertices per side. Join the corresponding
// pattern codes for each actual trial. Every shared lead fixes one bit.
#[derive(Clone, Copy)]
struct View {
    leads: u8,
    col: [u8; 10],
}
fn possible(cols: &[N]) -> bool {
    let mut views = Vec::new();
    for i in 0..cols.len() {
        for j in i + 1..cols.len() {
            let col: [u8; 10] =
                std::array::from_fn(|q| (((cols[i] >> q) & 1) + 2 * ((cols[j] >> q) & 1)) as u8);
            if col.iter().fold(0usize, |m, &t| m | (1 << t)) != 15 {
                return false;
            }
            let v = View {
                leads: ((1 << i) | (1 << j)),
                col,
            };
            for View { leads, col: x } in &views {
                let mut cc = [1u8, 2, 4, 8, 16, 32, 64, 128];
                let needed = 1usize << (leads & v.leads).count_ones();
                let mut count = 8usize;
                for (&a, &b) in x.iter().zip(v.col.iter()) {
                    let r = cc[a as N];
                    let s = cc[4 + b as N];
                    if r != s {
                        let joined = r | s;
                        for z in &mut cc {
                            if *z & joined != 0 {
                                *z = joined
                            }
                        }
                        count -= 1;
                        if count == needed {
                            break;
                        }
                    }
                }
                if count != needed {
                    return false;
                }
            }
            views.push(v)
        }
    }
    true
}
fn expand(d: N, mut rest: u128, nb: &[u128], n: &mut [N; 9]) {
    n[d] += 1;
    while rest != 0 {
        let k = rest.trailing_zeros() as N;
        rest &= rest - 1;
        expand(d + 1, rest & nb[k], nb, n)
    }
}
fn census(out: &mut impl Write) -> io::Result<()> {
    let mut stars = [0usize; 5];
    let mut bit = 1;
    for i in 0..5 {
        for j in i + 1..5 {
            stars[i] |= bit;
            stars[j] |= bit;
            bit *= 2
        }
    }
    let possible_fives: Vec<_> = (0usize..512).filter(|v| v.count_ones() == 5).collect();
    for k in 2..=5 {
        let mut pool = stars[..k].to_vec();
        let mut enabled = 0u128;
        for (i, &x) in possible_fives.iter().enumerate() {
            pool.push(x);
            if possible(&pool) {
                enabled |= 1 << i
            }
            pool.pop();
        }
        let mut edges = vec![0u128; possible_fives.len()];
        for (i, &a) in possible_fives.iter().enumerate() {
            pool.push(a);
            for j in i..possible_fives.len() {
                let b = possible_fives[j];
                let left = enabled >> i & 1;
                let right = enabled >> j & 1;
                let mut ok = left != 0 && right != 0;
                if ok && i != j {
                    pool.push(b);
                    ok = possible(&pool);
                    pool.pop();
                    if ok {
                        edges[i] |= 1 << j;
                        edges[j] |= 1 << i
                    }
                }
                writeln!(
                    out,
                    "3 {k} {a} {b} 0 0 {left} {right} {} {} {} {}",
                    N::from(ok),
                    8 - k,
                    (a & b).count_ones(),
                    (a ^ b).count_ones()
                )?
            }
            pool.pop();
        }
        let mut count = [0usize; 9];
        expand(0, enabled, &edges, &mut count);
        let high = (0..9).rfind(|&t| count[t] != 0).unwrap();
        for h in 0..9 {
            writeln!(
                out,
                "4 {k} {h} 0 0 0 {} {} {} {high} {} {}",
                count[h],
                count[1],
                count[2],
                8 - k,
                N::from(count[8 - k] > 0)
            )?
        }
    }
    Ok(())
}
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    tables(&mut out)?;
    census(&mut out)?;
    out.flush()
}

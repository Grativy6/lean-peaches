//! Read hole-adjusted ranks, filter the breakpoints by comparisons,
//! and recover compatible worlds from the completed packet answers.
use std::io::{self, Write};
type N = usize;
fn alive(i: N, b: N) -> u128 {
    let h = [1, 16, 32][i];
    let k = 65 - h;
    let mut mask = 0;
    for j in 0..66 {
        if h == j || k == j {
            continue;
        }
        let ix = j - N::from(j > h) - N::from(j > k);
        if !(b..b + 17).contains(&ix) {
            mask |= 1 << j
        }
    }
    mask
}
fn bit(m: u128, j: N) -> N {
    ((m >> j) & 1) as N
}
fn protected(s: u128) -> N {
    2 * bit(s, 16) + bit(s, 49)
}

const STOCK: [N; 18] = [
    1, 32, 33, 64, 18, 20, 22, 24, 26, 28, 30, 35, 37, 39, 41, 43, 45, 47,
];
fn id(x: N) -> u32 {
    1u32 << STOCK.iter().position(|&r| r == x).unwrap()
}
fn rack(s: u128) -> u32 {
    STOCK
        .iter()
        .enumerate()
        .fold(0, |a, (j, &x)| a | ((bit(s, x) as u32) << j))
}
fn packet(a: &[N]) -> u32 {
    a.iter().fold(0, |w, &j| w | id(j))
}
fn batches(r: N, g: N, x: u32) -> (N, Vec<u32>) {
    if g == 0 {
        return (1, Vec::new());
    }
    let mut list = vec![];
    if g != 3 {
        let side = if g == 1 {
            [33, 64, 18, 32, 1]
        } else {
            [32, 1, 47, 33, 64]
        };
        list.push(packet(&side[..if r == 1 { 5 } else { 3 }]));
        let v = |j: N| x & id(side[j]) != 0;
        if v(0) != v(1) {
            return (if v(0) { 0 } else { 2 }, list);
        }
        let key = if v(2) { 3 } else { 4 };
        if r > 1 {
            list.push(id(side[key]))
        }
        return (if v(key) == v(2) { 0 } else { 2 }, list);
    }
    let steps: &[&[N]] = match r {
        1 => &[&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]],
        2 => &[&[4, 8, 12], &[1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14]],
        3 => &[&[8], &[3, 6, 11, 14], &[1, 2, 4, 5, 7, 9, 10, 12, 13]],
        _ => &[&[8], &[4, 12], &[2, 6, 10, 14], &[1, 3, 5, 7, 9, 11, 13]],
    };
    let mut possible = 32767u32;
    for (round, &pivots) in steps.iter().enumerate() {
        let mut next = possible;
        let mut keys = if round == 0 { id(1) | id(64) } else { 0 };
        for &k in pivots {
            let low = (1u32 << k) - 1;
            if possible & low == 0 || possible & !low == 0 {
                continue;
            }
            let tag = id(if k % 2 == 1 { 34 + k } else { 16 + k });
            keys |= tag;
            if round == 0 && ends_agree(x).is_some() {
                continue;
            }
            if (x & tag != 0) == (k % 2 == 1) {
                next &= low
            } else {
                next &= !low
            }
        }
        list.push(keys);
        if round == 0 {
            if let Some(z) = ends_agree(x) {
                return (z, list);
            }
        }
        possible = next;
        if possible.count_ones() == 1 {
            return (2 * ((possible.trailing_zeros() as N) % 2), list);
        }
    }
    unreachable!()
}
fn ends_agree(x: u32) -> Option<N> {
    if x & id(1) == 0 && x & id(64) == 0 {
        Some(0)
    } else if x & id(1) != 0 && x & id(64) != 0 {
        Some(2)
    } else {
        None
    }
}
fn survivors(group: N, used: u32, report: u32, worlds: &[(N, u32)]) -> (u32, u32, u32) {
    let (mut possible, mut histories, mut labels) = (0, 0, 0);
    for (j, &(g, t)) in worlds.iter().enumerate() {
        if group != g {
            continue;
        }
        let errors = (used & (report ^ t)).count_ones();
        if errors <= 1 {
            labels |= 1 << (j / 48);
            histories += 1;
            possible += if errors == 1 {
                1
            } else {
                65 - used.count_ones()
            };
        }
    }
    (possible, histories, labels)
}
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let rows: Vec<_> = (0..144)
        .map(|i| {
            let s = alive(i / 48, i % 48);
            (protected(s), rack(s))
        })
        .collect();
    for r in 1..=4 {
        for (idx, &(g, _)) in rows.iter().enumerate() {
            let (i, b) = (idx / 48, idx % 48);
            for w in 0..=66 {
                if w == 16 || w == 49 {
                    continue;
                }
                let bits = rack(alive(i, b) ^ (1u128 << w));
                let (letter, v) = batches(r, g, bits);
                assert_eq!(letter, i);
                let mut used = 0;
                for (step, &z) in v.iter().enumerate() {
                    assert!(used & z == 0 && z != 0);
                    used |= z;
                    let (pop, count, labels) = survivors(g, used, bits, &rows);
                    writeln!(
                        out,
                        "1 {r} {i} {b} {w} {step} {} {z} {} {pop} {count} {labels}",
                        z.count_ones(),
                        z & bits
                    )?;
                }
                writeln!(
                    out,
                    "0 {r} {i} {b} {w} 0 {g} {letter} {} {} {used} {}",
                    v.len(),
                    used.count_ones(),
                    used & bits
                )?
            }
        }
    }
    for j in 0..18 {
        let mut alarms = 0;
        for i in 0..144 {
            for k in (i / 48 + 1) * 48..144 {
                if rows[i].0 != rows[k].0 {
                    continue;
                }
                let m = (rows[i].1 ^ rows[k].1) & !(1 << j);
                if m.count_ones() <= 2 {
                    if alarms == 0 {
                        let mut x = STOCK
                            .iter()
                            .enumerate()
                            .filter(|(n, _)| m >> n & 1 == 1)
                            .map(|(_, &t)| t)
                            .collect::<Vec<_>>();
                        x.sort_unstable();
                        assert_eq!(x.len(), 2);
                        write!(
                            out,
                            "2 {j} 0 0 0 0 {i} {k} {} {} {} ",
                            rows[i].0, x[0], x[1]
                        )?
                    }
                    alarms += 1;
                }
            }
        }
        assert!(alarms > 0);
        writeln!(out, "{alarms}")?
    }
    // Fill the capacity table forward, with e capped at two.
    let mut last = [[0usize; 3]; 17];
    for r in 1..=4 {
        let mut curr = [[0usize; 3]; 17];
        for n in 0..=16 {
            for e in 0..=2 {
                if r == 1 {
                    curr[n][e] = match n + e {
                        0 => 0,
                        1 => 1,
                        a => a - 1,
                    };
                    continue;
                }
                let mut best = 1;
                for left in 0..=n {
                    for used in 0..=n - left {
                        let parts = 1 + n - left - used;
                        best = best.max(parts * last[left][(e + used).min(2)]);
                    }
                }
                curr[n][e] = best;
            }
            let [a, b, c] = curr[n];
            writeln!(
                out,
                "3 {r} {n} 0 0 0 {a} {b} {c} {} {} {}",
                N::from(a >= 15),
                N::from(b >= 15),
                N::from(c >= 15)
            )?
        }
        last = curr;
    }
    out.flush()
}

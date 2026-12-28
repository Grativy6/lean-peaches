//! Invert Turn at every delivered stamp. Count schedules directly by
//! deficits from the largest permitted entry. Reconstruct #064 by occupied rank.
use std::io::{self, Write};
type N = usize;
fn u(x: N) -> N {
    [0, 1, 2, 3, 3, 2, 1, 0][x & 7]
}
fn cell(x: N) -> N {
    u(x) + 4 * u(x >> 3)
}
fn bent(t: N, a: N, b: N) -> Option<(N, N)> {
    if t == 12 {
        if b < 2 && a != b {
            return Some(((a ^ b) - 1, b));
        }
        if a < 2 && b != (1 - a) {
            return Some((2 + (b ^ (1 - a)), 1 - a));
        }
        return None;
    }
    let q = t / 6;
    let (u, v) = (a ^ q, b ^ q);
    let j = t % 6;
    let seat = match j {
        0 => {
            if u == 0 && v > 0 {
                2 + v
            } else {
                let old = N::from(v == 0);
                if u == old {
                    return None;
                }
                (u ^ old) - 1
            }
        }
        1 | 2 => {
            if u != j + 1 {
                (u ^ (j + 1)) - 1
            } else if v != 0 {
                v + 2
            } else {
                return None;
            }
        }
        _ => {
            if v != j - 2 {
                (v ^ (j - 2)) + 2
            } else if u != 1 {
                (u ^ 1) - 1
            } else {
                return None;
            }
        }
    };
    Some((seat, q))
}
#[derive(Clone, Copy)]
struct Case {
    position: N,
    role: N,
    phase: N,
}
fn use_case(t: N, y: N) -> Option<Case> {
    bent(t, u(y), u(y >> 3)).map(|(position, phase)| {
        let old = y ^ (1 << position);
        let role = cell(old) + if position >= 3 { 16 } else { 0 };
        Case {
            position,
            role,
            phase,
        }
    })
}

// Four columns with maximum entry cap. Need equal, small deficits in each.
fn choose4(n: N) -> u64 {
    [1, 4, 6, 4, 1].get(n).copied().unwrap_or(0)
}
fn spectrum(d: N) -> (N, N, N, u64, u64, u64) {
    let n = (0..).find(|n| n - (n + 3) / 4 >= d).unwrap();
    let cap = n - d;
    let debt = 4 * cap - n;
    let mut options = Vec::new();
    for a in 0..=debt {
        for b in 0..=debt {
            for c in 0..=debt {
                for e in 0..=debt {
                    if a + b + c + e == debt && a.max(b).max(c).max(e) <= cap {
                        options.push([a, b, c, e])
                    }
                }
            }
        }
    }
    let (mut cnt, mut real, mut clear) = (0u64, 0u64, 0u64);
    for a in &options {
        for b in &options {
            for c in &options {
                let mut e = [0; 4];
                let mut good = true;
                for i in 0..4 {
                    let col = a[i] + b[i] + c[i];
                    if col > debt || debt - col > cap {
                        good = false;
                        break;
                    }
                    e[i] = debt - col;
                }
                if !good {
                    continue;
                }
                cnt += 1;
                let mut ways = 1;
                let mut simple = true;
                for t in [a, b, c, &e].iter().flat_map(|r| r.iter()) {
                    ways *= choose4(cap - t);
                    simple &= cap - t <= 1;
                }
                real += ways;
                clear += simple as u64;
            }
        }
    }
    (4 * n, n, options.len(), cnt, real, clear)
}

fn survivor(i: N, start: N) -> u128 {
    let h = [1, 16, 32][i];
    let k = 65 - h;
    (0..66).filter(|&x| x != h && x != k).fold(0, |mask, x| {
        let rank = x - N::from(x > h) - N::from(x > k);
        if (start..start + 17).contains(&rank) {
            mask
        } else {
            mask | (1u128 << x)
        }
    })
}
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut used = [[0u8; 6]; 64];
    let mut reads = [0u32; 16];
    for t in 0..13 {
        for y in 0..64 {
            if let Some(k) = use_case(t, y) {
                let i = k.position;
                let r = k.role;
                let g = k.phase ^ ((y & 7).count_ones() as N & 1);
                let x = y ^ (1 << i) ^ (63 * g);
                let c = cell(y);
                used[x][i] |= 1 << g;
                reads[c] |= 1 << r;
                writeln!(
                    out,
                    "0 {x} {i} {g} 0 0 {y} {t} {c} {r} {} {}",
                    i + 6 * g,
                    1u32 << r
                )?;
            }
        }
    }
    assert!(used.into_iter().flatten().all(|b| b == 3));
    assert!(reads.iter().all(|v| v.count_ones() == 6));
    for q in 0u32..65536 {
        let mut count = [0u8; 32];
        for c in 0..16 {
            if q >> c & 1 == 1 {
                let mut rr = reads[c];
                while rr != 0 {
                    count[rr.trailing_zeros() as N] += 1;
                    rr &= rr - 1
                }
            }
        }
        let least = count.iter().min().unwrap();
        let mut weak = 0u32;
        let mut touched = 0;
        for (i, k) in count.iter().enumerate() {
            if k == least {
                weak |= 1 << i
            };
            if *k > 0 {
                touched += 1
            }
        }
        writeln!(
            out,
            "1 {q} 0 0 0 0 {} {least} {} {} {touched} {weak}",
            q.count_ones(),
            weak.trailing_zeros(),
            weak.count_ones()
        )?
    }
    for d in 0..=24 {
        let (a, b, c, e, f, g) = spectrum(d);
        writeln!(out, "2 {d} 0 0 0 0 {a} {b} {c} {e} {f} {g}")?
    }
    let trusted = (1u128 << 16) | (1u128 << 49);
    let extra = [1, 32, 33, 64]
        .into_iter()
        .chain((18..32).step_by(2))
        .chain((35..49).step_by(2))
        .fold(0u128, |m, x| m | (1u128 << x));
    for i in 0..3 {
        for b in 0..48 {
            for j in i + 1..3 {
                for c in 0..48 {
                    let m = survivor(i, b) ^ survivor(j, c);
                    let gap: u32 = [(1, 2), (16, 3), (49, 3), (64, 2), (32, 1), (2, 1)]
                        .into_iter()
                        .map(|(x, w)| if m & (1u128 << x) != 0 { w } else { 0 })
                        .sum();
                    writeln!(
                        out,
                        "3 {i} {b} {j} {c} 0 {} {} {} {gap} {} {}",
                        m as u32,
                        (m >> 32) as u32,
                        m >> 64,
                        (m & trusted).count_ones(),
                        (m & extra).count_ones()
                    )?
                }
            }
        }
    }
    out.flush()
}

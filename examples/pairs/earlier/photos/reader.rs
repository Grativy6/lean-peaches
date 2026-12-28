//! Price by missing-photo assignments and alternating ledgers.
use std::io::{self, Write};
type U = usize;
fn zigzag(m: U, p: U) -> bool {
    let mut last = None;
    let mut runs = 0;
    for j in 0..m {
        if p & (1 << j) != 0 && Some(j % 2) != last {
            last = Some(j % 2);
            runs += 1
        }
    }
    runs >= 3
}
fn pairs(out: &mut impl Write) {
    for m in 0..=6 {
        for p in 0usize..1 << m {
            for q in 0usize..1 << m {
                let common = p & q;
                for s in [0, 1] {
                    writeln!(
                        out,
                        "0 {m} {s} {p} {q} 0 {common} {} {}",
                        common.is_power_of_two() as U,
                        zigzag(m, common) as U
                    )
                    .unwrap()
                }
            }
        }
    }
}
// At the next seat every sale except the one for fault i reverses.
// Visit witnesses to ones before witnesses to zeroes, retaining ties in order.
fn margins(m: U, s: U, a: U, p: U) -> [U; 4] {
    let mut current = 0;
    for i in 0..m {
        if (i + s) % 2 == 1 {
            current |= p & (1 << i)
        }
    }
    let mut against = (m + 1, 0);
    let mut one = (m + 1, 0);
    let mut zero = (m + 1, 0);
    for i in 0..=m {
        let off = p ^ current;
        let up = current.count_ones() as U;
        let down = off.count_ones() as U;
        if up < one.0 {
            one = (up, current)
        }
        if down < zero.0 {
            zero = (down, off)
        }
        let t = if current & (1 << a) == 0 {
            current
        } else {
            off
        };
        let size = t.count_ones() as U;
        if size < against.0 {
            against = (size, t)
        }
        current = off ^ (p & (1 << i));
    }
    let any = if one.0 <= zero.0 { one } else { zero };
    [against.0, any.0, against.1, any.1]
}
fn groups(out: &mut impl Write) {
    for m in 1..=13 {
        let full = (1usize << m) - 1;
        for a in 0..if m > 9 { 1 } else { m } {
            let mut p = full;
            while p != 0 {
                if p & (1 << a) != 0 {
                    for s in [0, 1] {
                        let [x, y, u, v] = margins(m, s, a, p);
                        writeln!(out, "2 {m} {s} {a} {p} 0 {x} {y} {u} {v}").unwrap()
                    }
                }
                p = (p - 1) & full;
            }
        }
    }
}
fn albums(d: U, m: U, out: &mut impl Write) {
    // Nonempty bit set of photos missing each rival. A singleton set
    // denotes exactly the rivals recovered by suppressing one photograph.
    let radix = (1usize << d) - 1;
    let mut freq = vec![vec![vec![0usize; m + 1]; 5]; 2];
    for a in 0..m {
        let mut levels = vec![(0, 0); 1usize << m];
        for (p, entry) in levels.iter_mut().enumerate() {
            if p & (1 << a) != 0 {
                let [x, y, _, _] = margins(m, 0, a, p);
                *entry = (x, y)
            }
        }
        for mut code in 0..radix.pow((m - 1) as u32) {
            let mut survivors = [1usize << a; 4];
            let mut width = [m; 4];
            for j in 0..m {
                if j == a {
                    continue;
                }
                let lost = 1 + code % radix;
                code /= radix;
                if lost.is_power_of_two() {
                    survivors[lost.trailing_zeros() as U] |= 1 << j
                }
                for (i, v) in width.iter_mut().enumerate().take(d) {
                    *v -= (lost >> i) & 1
                }
            }
            let b = *width[..d].iter().max().unwrap();
            let (weak, strong) = survivors[..d]
                .iter()
                .map(|&p| levels[p])
                .fold((4, 4), |(x, y), (u, v)| (x.min(u), y.min(v)));
            for h in 1..=weak {
                freq[0][h][b] += 1
            }
            for h in 1..=strong {
                freq[1][h][b] += 1
            }
        }
    }
    for h in 1..=4 {
        let (mut w, mut t) = (0, 0);
        for b in 0..=m {
            w += freq[0][h][b];
            t += freq[1][h][b];
            assert_eq!(w > 0, 2 * h * d < m && 2 * h * (d - 1) < b);
            assert_eq!(w > 0, t > 0);
            for s in [0, 1] {
                writeln!(out, "1 {m} {s} {d} {h} {b} {w} {t}").unwrap()
            }
        }
    }
}
fn minimum(out: &mut impl Write) {
    for k in 1usize..=6 {
        let m = 2 * k + 1;
        for d in 1..=k {
            if k % d != 0 {
                continue;
            }
            let h = k / d;
            for raw in 0..d.pow(k as u32) {
                let mut owner = raw;
                let mut code = 0;
                let mut assigned = [0usize; 6];
                for j in 0..k {
                    let i = owner % d;
                    owner /= d;
                    assigned[i] |= 6 << (2 * j);
                    code += i * 7usize.pow(j as u32);
                }
                if assigned[..d].iter().any(|v| v.count_ones() as U != 2 * h) {
                    continue;
                }
                for (i, v) in assigned.iter().enumerate().take(d) {
                    writeln!(
                        out,
                        "3 {m} {d} {h} {code} {i} {} {}",
                        ((1 << m) - 1) ^ v,
                        v | 1
                    )
                    .unwrap()
                }
            }
        }
    }
}
fn histories(out: &mut impl Write) {
    for j in 0..=2 {
        for s in [0, 1] {
            for u in [0, 1] {
                for v in [0, 1] {
                    let hidden = s ^ u ^ v;
                    let (a, b) = match j {
                        0 => (hidden, u),
                        1 => (u, hidden),
                        _ => (u, v),
                    };
                    writeln!(out, "4 {j} {s} {u} {v} 0 {}", 1 << (2 * a + b)).unwrap()
                }
            }
        }
    }
}
fn main() {
    let mut out = io::BufWriter::new(io::stdout().lock());
    pairs(&mut out);
    groups(&mut out);
    histories(&mut out);
    minimum(&mut out);
    for (d, end) in [(1, 9), (2, 11), (3, 7), (4, 5)] {
        for m in 1..=end {
            albums(d, m, &mut out)
        }
    }
    out.flush().unwrap()
}

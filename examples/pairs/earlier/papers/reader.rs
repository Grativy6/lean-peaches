//! Independent paths via the affine decoder, window loads and bit-set intersections.
use std::io::{self, Write};

fn boards(out: &mut impl Write) {
    for n in 1..=7usize {
        for code in 0..1usize << (2 * n) {
            let mut lo = 0;
            let mut hi = (code & 3) as i32;
            let mut base = 0; // At stall i the sale is base + (-1)^i * t.
            for i in 0..n {
                if i % 2 == 0 {
                    lo = lo.max(-base)
                } else {
                    hi = hi.min(base)
                }
                base = ((code >> (2 * i)) & 3) as i32 - base;
            }
            if n % 2 == 0 {
                if base != 0 {
                    hi = -1
                }
            } else if base % 2 == 0 {
                lo = lo.max(base / 2);
                hi = hi.min(base / 2);
            } else {
                hi = -1
            }
            let count = (hi + 1 - lo).max(0);
            if count == 0 {
                lo = -1;
                hi = -1
            }
            let mut different = 0u64;
            if count > 1 {
                for i in 0..n {
                    for j in 0..n {
                        if (i + j) % 2 == 0 {
                            different |= 1 << (i * n + j)
                        }
                    }
                }
            }
            writeln!(out, "0 {n} {code} 0 0 {count} {lo} {hi} {different}").unwrap();
        }
    }
}
fn ordered(out: &mut impl Write) {
    for n in 1..=14usize {
        for k in 1..=n {
            let slots = (n + 1).saturating_sub(2 * k);
            for used in 0..(1usize << slots) {
                let m = used << k;
                let price = (0..n)
                    .map(|i| ((m >> i) & ((1 << k) - 1)).count_ones())
                    .max()
                    .unwrap();
                let mut prev = 0;
                let mut least = n;
                let mut exposed = 0;
                for cut in 1..=n {
                    if cut == n || m & (1 << cut) != 0 {
                        least = least.min(cut - prev);
                        if cut - prev == 1 {
                            exposed |= 1 << prev
                        }
                        prev = cut;
                    }
                }
                let count = 1 + m.count_ones();
                writeln!(out, "1 {n} {k} {m} 0 {price} {count} {least} {exposed}").unwrap();
            }
            for q in 0..=n + 1 {
                let classes = 1 + (slots / k) * q.min(k) + q.min(slots % k);
                let short = if q == 0 || slots == 0 {
                    n
                } else if q == 1 || slots == 1 {
                    k
                } else {
                    1
                };
                let exposed = if n == 1 || (k == 1 && q > 0) {
                    (1usize << n) - 1
                } else if q >= 2 && n > 2 * k {
                    ((1usize << (n - 2 * k)) - 1) << k
                } else {
                    0
                };
                writeln!(out, "2 {n} {k} {q} 0 {classes} {short} {exposed}").unwrap();
            }
        }
    }
}
fn pies(out: &mut impl Write) {
    for k in 1..=6 {
        for t in 0..=2 * k {
            let (a, b, n, m, l, r) = if t < k {
                (0, 1, k + 1, k, 0, k - 1)
            } else if t == k {
                (0, 0, k + 1, k + 1, k, k)
            } else {
                (1, 0, k, k + 1, k + 1, 2 * k)
            };
            writeln!(out, "3 {k} {t} 0 0 {a} {b} {n} {m} {l} {r}").unwrap();
        }
    }
}
fn disordered(out: &mut impl Write) {
    for n in 4..=8 {
        let all = (1u32 << n) - 1;
        for k in 2..=n / 2 {
            let reports: Vec<_> = (1..all)
                .filter(|x| x & 1 == 0 && x.count_ones().min((all ^ x).count_ones()) >= k)
                .collect();
            for &x in &reports {
                for &y in &reports {
                    if x > y {
                        continue;
                    }
                    let mut least = n;
                    let mut count = 0;
                    let mut unique = 0;
                    for cell in [x & y, x & !y, y & !x, all & !(x | y)] {
                        if cell == 0 {
                            continue;
                        }
                        count += 1;
                        least = least.min(cell.count_ones());
                        if cell.is_power_of_two() {
                            unique |= cell
                        }
                    }
                    writeln!(out, "4 {n} {k} {x} {y} {count} {least} {unique}").unwrap();
                }
            }
        }
    }
}
fn main() {
    let mut out = io::BufWriter::new(io::stdout().lock());
    boards(&mut out);
    ordered(&mut out);
    pies(&mut out);
    disordered(&mut out);
    out.flush().unwrap();
}

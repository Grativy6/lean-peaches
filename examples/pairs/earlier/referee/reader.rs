//! Count causes without enumerating hidden vote values.
use std::io::{self, Write};
type U = usize;
fn choose(n: U, k: U) -> U {
    (0..k).fold(1, |z, i| z * (n - i) / (i + 1))
}
fn panels(out: &mut impl Write) {
    for n in 0..=6 {
        for board in 0..3usize.pow(n as u32) {
            let mut z = board;
            let mut count = [0usize; 3];
            for _ in 0..n {
                count[z % 3] += 1;
                z /= 3
            }
            let [w, no, yes] = count;
            for k in 0..=3 {
                for s in 0..=2 {
                    for m in 0..=2 {
                        let forced = w.saturating_sub(s + m);
                        let possible = U::from(yes + forced <= k) + 2 * U::from(no + forced <= k);
                        let mut both = 0;
                        let mut same = 0;
                        for covered in 0..=m.min(w) {
                            for delay in 0..=s.min(w - covered) {
                                let refused = w - covered - delay;
                                if yes.max(no) + refused > k {
                                    continue;
                                }
                                let mult = choose(w, covered) * choose(w - covered, delay);
                                both += mult;
                                if yes + no + covered + 2 * refused <= 2 * k {
                                    same += mult
                                }
                            }
                        }
                        let criterion =
                            possible == 3 && yes + no + w.saturating_sub(s) + forced <= 2 * k;
                        assert_eq!(same > 0, criterion);
                        writeln!(
                            out,
                            "0 {n} {board} {k} {s} {m} 0 0 {possible} {both} {same}"
                        )
                        .unwrap();
                    }
                }
            }
        }
    }
}
// Bits of yes counts in [lo,hi]. hi is inclusive.
fn interval(lo: U, hi: U) -> U {
    ((2usize << hi) - 1) & !((1usize << lo) - 1)
}
fn columns(out: &mut impl Write) {
    for n in 0..=9usize {
        for w in 0..=7.min(n) {
            let v = n - w;
            for k in 0..=n {
                for s in 0..=w {
                    for m in 0..=w {
                        let a = w.saturating_sub(s + m);
                        let b = k.min(w);
                        let fixed = U::from(2 * k < v + 2 * a);
                        if a > b {
                            writeln!(out, "1 {n} {w} {k} {s} {m} 0 0 0 0 0 0 0 {fixed}").unwrap();
                            continue;
                        }
                        let lo = v.min(k - b);
                        let hi = v.min(k - a);
                        let p = v / 2;
                        let blind = hi.max(p) + 1 - lo.max(p);
                        let strict = hi + 1 - lo;
                        let seen = if blind > 1 { 2 } else { 1 };
                        let check = if lo == hi {
                            1
                        } else if 2 * (lo + 1) < v && v < 2 * hi {
                            3
                        } else {
                            2
                        };
                        writeln!(
                            out,
                            "1 {n} {w} {k} {s} {m} 0 0 {} {blind} {strict} {seen} {check} {fixed}",
                            b + 1 - a
                        )
                        .unwrap();
                        for r in a..=b {
                            for t in r + 1..=b {
                                let u = v.min(k - r);
                                let l = v.min(k - t);
                                let diff = if l == u {
                                    0
                                } else {
                                    interval(l + 1, u) | interval(v - u, v - l - 1)
                                };
                                let common = diff & (interval(0, l) | interval(v - l, v));
                                assert_eq!(common == 0, l == u || l + u < v);
                                writeln!(out, "2 {n} {w} {k} {s} {m} {r} {t} {common} {diff}")
                                    .unwrap();
                            }
                        }
                    }
                }
            }
        }
    }
}
fn main() {
    let mut out = io::BufWriter::new(io::stdout().lock());
    panels(&mut out);
    columns(&mut out);
    out.flush().unwrap();
}

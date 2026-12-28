//! Compute return paths and prices without listing whole draws.
use std::io::{self, Write};
type U = usize;
type Matrix = [U; 4];
fn map(word: U, i: U) -> U {
    (word / 3usize.pow(i as u32)) % 3
}
fn fusion(out: &mut impl Write) {
    for g in 0..27 {
        for ends in 0..9 {
            let (a, c) = (ends / 3, ends % 3);
            for left in 0..6 {
                for right in 0..6 {
                    for offer in 0..6 {
                        let x = left % 3;
                        let y = right % 3;
                        let first = U::from(map(g, a) == x);
                        let last = U::from(map(g, y) == c);
                        let valid = U::from(left == right && left == offer);
                        // This route uses the actual draw and middle name, with no packing.
                        let common = (0..2).any(|draw| {
                            (0..3).any(|middle| {
                                left == 3 * draw + middle
                                    && right == 3 * draw + middle
                                    && offer == 3 * draw + middle
                                    && map(g, a) == middle
                                    && map(g, middle) == c
                            })
                        });
                        writeln!(
                            out,
                            "0 {g} {ends} {left} {right} {offer} {first} {last} {valid} {}",
                            U::from(common)
                        )
                        .unwrap();
                    }
                }
            }
        }
    }
}
fn mat(m: U) -> Matrix {
    [m & 1, (m >> 1) & 1, (m >> 2) & 1, (m >> 3) & 1]
}
fn product([a, b, c, d]: Matrix, [e, f, g, h]: Matrix) -> Matrix {
    [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h]
}
// Prefix/suffix products give the return path counts for each edge.
fn projections(ring: &[Matrix]) -> (U, Vec<U>) {
    let mut prefixes = vec![[1, 0, 0, 1]];
    for &t in ring {
        prefixes.push(product(*prefixes.last().unwrap(), t))
    }
    let n = ring.len();
    let mut after = [1, 0, 0, 1];
    let mut live = vec![0; n];
    for i in (0..n).rev() {
        let rest = product(after, prefixes[i]);
        for e in 0..4 {
            if ring[i][e] > 0 && rest[(e % 2) * 2 + e / 2] > 0 {
                live[i] |= 1 << e
            }
        }
        after = product(ring[i], after)
    }
    (after[0] + after[3], live)
}
fn triangles(out: &mut impl Write) {
    let input = |m: U| U::from(m & 3 > 0) + 2 * U::from(m & 12 > 0);
    let output = |m: U| U::from(m & 5 > 0) + 2 * U::from(m & 10 > 0);
    for word in 0..4096 {
        let (a, b, c) = (word & 15, (word >> 4) & 15, word >> 8);
        let local =
            a > 0 && output(a) == input(b) && output(b) == input(c) && output(c) == input(a);
        let odd = [a, b, c].iter().all(|&x| x == 6 || x == 9)
            && [a, b, c].iter().filter(|&&x| x == 6).count() % 2 == 1;
        let (count, t) = projections(&[mat(a), mat(b), mat(c)]);
        writeln!(
            out,
            "1 3 {a} {b} {c} 0 {} {count} {} {} {} {}",
            U::from(local),
            t[0],
            t[1],
            t[2],
            U::from(odd)
        )
        .unwrap();
    }
}
fn price(n: U, g: U, m: U) -> (i32, U) {
    let mut phase = 0;
    let mut doubles = 0;
    let mut ones = [0, 0];
    let mut twos = [0, 0];
    let mut triples = 0;
    for i in 0..n {
        let cell = (m >> (2 * i)) & 3;
        if cell == 3 {
            doubles += 1
        }
        let old = ones;
        for x in 0..2 {
            if cell & (1 << x) != 0 {
                let u = x ^ phase;
                triples += twos[1 - u];
                ones[u] += 1;
            }
        }
        for x in 0..2 {
            if cell & (1 << x) != 0 {
                twos[x ^ phase] += old[1 - (x ^ phase)]
            }
        }
        phase ^= (g >> i) & 1;
    }
    if phase == 0 {
        (0, 1)
    } else if triples > 0 {
        (3, triples)
    } else if doubles >= 2 {
        (4, doubles * (doubles - 1) / 2)
    } else {
        (-1, 0)
    }
}
fn analyze(n: U, g: U, m: U, out: &mut impl Write) {
    let mut tables = vec![[0; 4]; n];
    for (i, row) in tables.iter_mut().enumerate() {
        for x in 0..2 {
            let pos = 2 * x + (x ^ ((g >> i) & 1));
            row[pos] = 1;
            row[pos ^ 1] = (m >> (2 * i + x)) & 1;
        }
    }
    let (count, live) = projections(&tables);
    let (mut old, mut added) = (0, 0);
    for (i, &z) in live.iter().enumerate() {
        for x in 0..2 {
            let pos = 2 * x + (x ^ ((g >> i) & 1));
            if z & (1 << pos) != 0 {
                old |= 1 << (2 * i + x)
            }
            if z & (1 << (pos ^ 1)) != 0 {
                added |= 1 << (2 * i + x)
            }
        }
    }
    let ok = old == (1 << (2 * n)) - 1 && added == m;
    let (p, c) = price(n, g, m);
    writeln!(
        out,
        "2 {n} {g} {m} 0 0 {count} {old} {added} {} {p} {c}",
        U::from(ok)
    )
    .unwrap();
}
fn main() {
    let mut out = io::BufWriter::new(io::stdout().lock());
    fusion(&mut out);
    triangles(&mut out);
    for n in 1..=7 {
        for g in 0usize..(1 << n) {
            let all = n <= 5 || g == 0 || g == (1 << (n - 1));
            if !all && g.count_ones() % 2 == 0 {
                continue;
            }
            for m in 0usize..(1 << (2 * n)) {
                if all || m.count_ones() <= 3 {
                    analyze(n, g, m, &mut out)
                }
            }
        }
    }
    out.flush().unwrap();
}

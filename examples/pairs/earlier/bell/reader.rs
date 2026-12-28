//! Count odd gaps and pair nearby faults. Separately compute adaptive and
//! fixed prices for every possible dependence of the report on the amount.
use std::io::{self, Write};
type U = usize;
fn ceil_log(n: U) -> U {
    if n < 2 {
        0
    } else {
        (n - 1).ilog2() as usize + 1
    }
}
fn points(n: U, m: U) -> Vec<U> {
    (0..n).filter(|j| m >> j & 1 == 1).collect()
}

// The selected edges form disjoint paths unless every gap is odd.
fn matching(gaps: &[U]) -> U {
    let len = gaps.len();
    if let Some(start) = gaps.iter().position(|d| d % 2 == 0) {
        // Both endpoints are free just after a forbidden edge.
        let mut open = true;
        let mut chosen = 0;
        for i in 1..=len {
            let odd = gaps[(i + start) % len] % 2 == 1;
            if odd && open {
                chosen += 1;
                open = false
            } else {
                open = true
            }
        }
        chosen
    } else {
        len / 2
    }
}
fn shared(n: U, p: U, out: &mut impl Write) {
    let xs = points(n, p);
    let l = xs.len();
    let gaps: Vec<_> = xs
        .windows(2)
        .map(|a| a[1] - a[0])
        .chain(std::iter::once(n + xs[0] - xs[l - 1]))
        .collect();
    let r = gaps.iter().filter(|&&d| d % 2 != 0).count();
    let fixed = if l == 1 { 0 } else { l - matching(&gaps) };
    writeln!(
        out,
        "0 {n} {p} 0 {} {r} {} {l} {} {fixed} {}",
        U::from(r >= 3),
        1 + ceil_log(r),
        1 + ceil_log(l),
        ceil_log(l)
    )
    .unwrap();
    for i in 0..n {
        let odd = xs.iter().filter(|&&j| ((j + n - i) % n) % 2 == 1).count();
        let next = xs.partition_point(|&j| j < i);
        let skip = gaps[(next + l - 1) % l];
        let runs = r + U::from(skip % 2 == 0);
        writeln!(
            out,
            "1 {n} {p} {i} {odd} {} {}",
            1 + ceil_log(runs),
            1 + ceil_log(odd.max(l - odd))
        )
        .unwrap();
    }
}
// For a chosen opening book, each answer gives an ordered list of
// candidates. A change of amount forces a cut in the intervening interval.
fn separate(n: U, a: U, b: U) -> (U, U) {
    if a == 0 || b == 0 {
        return (0, 0);
    }
    let mut adaptive = n;
    let mut panel = n;
    for i in 0..n {
        let mut needed = Vec::new();
        let mut depth = 0;
        for branch in 0..=1 {
            let mut last = None;
            let mut runs = 0;
            for j in 0..n {
                let amount = (j % 2) ^ branch;
                let mask = if amount == 0 { a } else { b };
                if mask >> ((i + j) % n) & 1 == 0 {
                    continue;
                }
                if let Some((z, s)) = last {
                    if s != amount {
                        runs += 1;
                        needed.push((j, z + 1))
                    }
                } else {
                    runs = 1
                }
                last = Some((j, amount))
            }
            depth = depth.max(ceil_log(runs));
        }
        adaptive = adaptive.min(1 + depth);
        needed.sort_unstable();
        let mut recent = 0;
        let mut used = 1;
        for (end, start) in needed {
            if recent < start {
                recent = end;
                used += 1
            }
        }
        panel = panel.min(used);
    }
    (panel, adaptive)
}
fn main() {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for n in (1..=11).step_by(2) {
        for p in 1..(1 << n) {
            shared(n, p, &mut out)
        }
        if n <= 7 {
            for a in 0..(1 << n) {
                for b in 0..(1 << n) {
                    if a + b == 0 {
                        continue;
                    }
                    let (panel, adaptive) = separate(n, a, b);
                    writeln!(out, "2 {n} {a} {b} {panel} {adaptive}").unwrap();
                }
            }
        }
    }
    out.flush().unwrap()
}

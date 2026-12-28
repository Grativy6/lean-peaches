//! Read the 62 center coordinates. Find the sole quartet at unit width.
//! Independently calculate the best positive second slope up to 439/395.
//! The joint and the negative-slope case are handled by the proofs.
use std::collections::BTreeSet;
use std::io::{self, Read};
type P = (i64, i64);

fn parse(raw: &str) -> Result<Vec<P>, &'static str> {
    let mut out = Vec::new();
    let f = |v: &str| {
        v.parse::<i64>()
            .ok()
            .filter(|x| (-10000..=10000).contains(x))
            .ok_or("coordinate")
    };
    for line in raw.lines() {
        if out.len() >= 62 {
            return Err("too many");
        }
        let (x, y) = line.split_once(',').ok_or("need two coordinates")?;
        let p = (f(x)?, f(y)?);
        if out.contains(&p) {
            return Err("duplicate");
        }
        out.push(p);
    }
    if out.len() != 62 {
        return Err("expected 62 rows");
    }
    Ok(out)
}

fn wide(pts: &[P]) -> (u32, BTreeSet<u64>) {
    let mut dirs = vec![(1, 0), (0, 1)];
    for (i, &(x, y)) in pts.iter().enumerate() {
        for &(a, b) in &pts[..i] {
            dirs.push((y - b, a - x));
        }
    }
    let mut best = 0;
    let mut masks = BTreeSet::new();
    for (u, v) in dirs {
        let values: Vec<i64> = pts.iter().map(|(x, y)| u * x + v * y).collect();
        for &a in &values {
            let mut m = 0u64;
            for (j, &b) in values.iter().enumerate() {
                if b >= a && b - a <= u.abs() + v.abs() {
                    m |= 1u64 << j;
                }
            }
            let size = m.count_ones();
            if size > best {
                masks.clear();
                best = size
            }
            if size == best {
                masks.insert(m);
            }
        }
    }
    (best, masks)
}

// Work in t = run / (rise + run). Project a center to x - (x+y)*t.
// A common level exists iff every ordered difference is at most n/d.
// Numbers stay within i64: |dx|,|dy| <= 20000, d <= 1396,
// and cross products of candidates are below 56,000,001 squared.
fn lt(a: P, b: P) -> bool {
    a.0 * b.1 < b.0 * a.1
}
fn lowest(three: [P; 3], n: i64, d: i64) -> Option<P> {
    let mut lo = (395, 834);
    let mut hi = (1, 1);
    for (x, y) in three {
        for (s, z) in three {
            let a = d * (x - s) - n;
            let b = d * (x - s + y - z);
            if b > 0 && lt(lo, (a, b)) {
                lo = (a, b)
            }
            if b < 0 && lt((-a, -b), hi) {
                hi = (-a, -b)
            }
            if (b == 0 && a > 0) || lt(hi, lo) {
                return None;
            }
        }
    }
    Some(lo)
}
fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
fn main() {
    let mut s = String::new();
    if io::stdin().take(2049).read_to_string(&mut s).is_err() || s.len() > 2048 {
        eprintln!("invalid");
        std::process::exit(2)
    }
    let pts = parse(&s).unwrap_or_else(|e| {
        eprintln!("{e}");
        std::process::exit(2)
    });
    let (best, masks) = wide(&pts);
    println!("maximum {best} {}", masks.len());
    if best != 4 || masks.len() != 1 {
        return;
    }
    let m = *masks.first().unwrap();
    let unused: Vec<_> = (0..62).filter(|i| (m >> i) & 1 == 0).collect();
    println!("quartet {m}");

    for (n, d) in [(1396, 1396), (899, 1396)] {
        let mut total = 0;
        let mut live = 0;
        let mut best = (2, 1);
        let mut ties = Vec::new();
        for (a, &i) in unused.iter().enumerate() {
            for (b, &j) in unused[..a].iter().enumerate() {
                for &k in &unused[..b] {
                    total += 1;
                    if let Some(t) = lowest([pts[k], pts[j], pts[i]], n, d) {
                        live += 1;
                        if lt(t, best) {
                            best = t;
                            ties.clear()
                        }
                        if !lt(best, t) {
                            ties.push([k, j, i])
                        }
                    }
                }
            }
        }
        println!("width {n} {d} triples {total} feasible {live}");
        if live > 0 {
            let divisor = gcd(best.0, best.1);
            println!("slope {} {}", (best.1 - best.0) / divisor, best.0 / divisor);
            for [i, j, k] in ties {
                println!("trio {i} {j} {k}")
            }
        }
    }
}

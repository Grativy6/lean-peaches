//! Independent line construction in the original CSV order.
//! At step j, the target half-side is (1396000 - 497*j)/2792000.
//! Use opposite corners to build each line and check all 62 cells.
use std::io::{self, Read};
type P = (i128, i128);
fn parse(raw: &str) -> Result<Vec<P>, &'static str> {
    let mut out = Vec::new();
    let f = |v: &str| {
        v.parse::<i128>()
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

const D: i128 = 2792000;
fn sub(p: P, q: P) -> P {
    (p.0 - q.0, p.1 - q.1)
}
fn area(u: P, v: P) -> i128 {
    u.0 * v.1 - u.1 * v.0
}
fn dot(u: P, v: P) -> i128 {
    u.0 * v.0 + u.1 * v.1
}
fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b)
    }
    a.abs()
}
fn centered(p: P) -> P {
    (D * p.0, D * p.1)
}

fn build(pts: &[P]) -> Option<()> {
    // The row numbers name particular observations. This reader only accepts
    // the four anchor positions used in the study, in those slots.
    if pts[11] != (-510, 228)
        || pts[22] != (131, 80)
        || pts[56] != (239, -758)
        || pts[61] != (635, -320)
    {
        return None;
    }
    for j in 0..=1000 {
        let h = D / 2 - 497 * j;
        let p = sub(centered(pts[11]), (-h, -h));
        let r = sub(centered(pts[22]), (h, h));
        let q = sub(centered(pts[56]), (-h, h));
        let s = sub(centered(pts[61]), (h, -h));
        let a = sub(r, p);
        let b = sub(s, q);
        let (n, k) = (area(a, b), dot(a, b));
        if n <= 0 || k <= 0 {
            return None;
        }
        let g = gcd(n, k);
        // Intersection parameter p + t*a, with q on the other line.
        let cx = p.0 * n + area(sub(q, p), b) * a.0;
        if cx <= 700 * D * n || cx >= 900 * D * n {
            return None;
        }
        let mut labels = [0u64; 2];
        let mut tight = 0u64;
        for (arm, (start, dir)) in [(p, a), (q, b)].into_iter().enumerate() {
            let threshold = h * (dir.0.abs() + dir.1.abs());
            for (i, &pt) in pts.iter().enumerate() {
                let dist = area(dir, sub(centered(pt), start)).abs();
                if dist <= threshold {
                    if D * pt.0 + h >= 700 * D {
                        return None;
                    }
                    labels[arm] |= 1u64 << i;
                    if dist == threshold {
                        tight |= 1u64 << i
                    }
                }
            }
        }
        println!(
            "{j} {} {} {} {} {tight}",
            n / g,
            k / g,
            labels[0],
            labels[1]
        );
    }
    Some(())
}
fn main() {
    let mut raw = String::new();
    if io::stdin().take(2049).read_to_string(&mut raw).is_err() || raw.len() > 2048 {
        std::process::exit(2)
    }
    if parse(&raw).ok().and_then(|pts| build(&pts)).is_none() {
        eprintln!("invalid field");
        std::process::exit(2)
    }
}

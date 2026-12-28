//! Independent conic reader using the first three points as an affine basis.
//! Input is precisely five integer coordinate pairs in units of the current
//! decimal place. Count types at all 2^10 corners of the half-unit boxes.
//! This finite calculation alone cannot certify their interiors.
use num_bigint::BigInt as Z;
use std::io::{self, Read};
type Point = (i128, i128);
fn area(p: Point, q: Point, r: Point) -> i128 {
    (q.0 - p.0) * (r.1 - p.1) - (q.1 - p.1) * (r.0 - p.0)
}
fn classify(data: [Point; 5]) -> usize {
    let [p, q, r, s, t] = data;
    let det = area(p, q, r);
    if det == 0 {
        return 3;
    }
    // The first three become (0,0), (1,0), (0,1). The remaining unknowns
    // multiply x(x-1), xy and y(y-1) in this affine chart.
    let row = |h: Point| {
        let x = Z::from(area(p, h, r));
        let y = Z::from(area(p, q, h));
        (&x * (&x - det), &x * &y, &y * (&y - det))
    };
    let (a, b, c) = row(s);
    let (u, v, w) = row(t);
    let aa = &b * &w - &c * &v;
    let bb = &c * &u - &a * &w;
    let cc = &a * &v - &b * &u;
    if aa == Z::ZERO || cc == Z::ZERO || (&aa + &cc) == bb {
        return 3;
    }
    let disc = &bb * &bb - Z::from(4) * &aa * &cc;
    if disc > Z::ZERO {
        0
    } else if disc < Z::ZERO {
        1
    } else {
        2
    }
}
fn parse(raw: &str) -> Option<[Point; 5]> {
    let mut pts = Vec::new();
    // After doubling, differences under 4.1e18 give determinants below 3.4e37.
    let number = |s: &str| {
        s.parse::<i128>()
            .ok()
            .filter(|n| (-1_000_000_000_000_000_000..=1_000_000_000_000_000_000).contains(n))
    };
    for line in raw.lines() {
        let (a, b) = line.split_once(',')?;
        pts.push((number(a)?, number(b)?));
    }
    pts.try_into().ok()
}
fn main() {
    let mut raw = String::new();
    if io::stdin().take(513).read_to_string(&mut raw).is_err() || raw.len() > 512 {
        std::process::exit(2)
    }
    let data = parse(&raw).unwrap_or_else(|| std::process::exit(2));
    let mut count = [0; 4];
    let mut types = String::new();
    for mask in 0..1024u32 {
        let loc = |bit| if mask & (1u32 << bit) != 0u32 { 1 } else { -1 };
        let mut points = data;
        for (i, p) in points.iter_mut().enumerate() {
            *p = (p.0 * 2 + loc(2 * i), p.1 * 2 + loc(2 * i + 1))
        }
        let k = classify(points);
        types.push(['H', 'E', 'P', 'D'][k]);
        count[k] += 1;
    }
    println!(
        "{} {} {} {} {}",
        classify(data),
        count[0],
        count[1],
        count[2],
        count[3]
    );
    println!("{types}");
}

//! Read the same counts by inequalities, and price hidden families by pass covers.
use std::io::{self, Write};
type Num = usize;

fn digits(mut code: Num, n: Num, radix: Num) -> Vec<Num> {
    (0..n)
        .map(|_| {
            let x = code % radix;
            code /= radix;
            x
        })
        .collect()
}
fn key(v: &[Num]) -> Num {
    v.iter().rev().fold(0, |a, &b| 4 * a + b)
}

// If a perfect worker does not fit, buy relief from failures by spending the
// false-pass allowance on entire jobs. This is a 0/1 budget table.
fn skill(a: Num, b: Num, y: &[Num], d: &[Num]) -> Num {
    let total = d.iter().sum::<Num>();
    if total <= a {
        return if y.iter().all(|v| *v > b) { 2 } else { 3 };
    }
    let mut relief = vec![0; b + 1];
    for (&cost, &value) in y.iter().zip(d) {
        for j in (cost..=b).rev() {
            relief[j] = relief[j].max(relief[j - cost] + value);
        }
    }
    Num::from(relief[b] + a >= total)
}

// Defect sets in this column have to be eliminated simultaneously.
// Return the minimum number of further observations with this effect known.
fn column(n: Num, b: Num, y: &[Num], spare: Num, group: &[(Num, Num)], e: Num) -> Num {
    let rivals: Vec<_> = group
        .iter()
        .filter(|&&(f, m)| f > 0 && m & (1 << e) != 0)
        .map(|p| p.0)
        .collect();
    if rivals.is_empty() {
        return 0;
    }
    let mut best = Num::MAX;
    for k in 0..(b + 2).pow(n as u32) {
        let extra = digits(k, n, b + 2);
        let sum = extra.iter().sum::<Num>();
        if sum >= best {
            continue;
        }
        if rivals.iter().all(|f| {
            (0..n)
                .filter(|j| f >> j & 1 == 1)
                .map(|j| y[j] + extra[j])
                .sum::<Num>()
                > b
        }) {
            best = sum
        }
    }
    assert_ne!(best, Num::MAX);
    spare + best
}
fn record(out: &mut impl Write, a: Num, b: Num, y: &[Num], d: &[Num]) {
    let n = y.len();
    let args = format!("{} {} {} {} {}", n, a, b, key(y), key(d));
    let statuses = skill(a, b, y, d);
    for ballot in 0..9 {
        let (silent, heard) = (ballot % 3, ballot / 3);
        let effect = if silent == 1 || heard == 0 {
            1
        } else if silent == 0 && heard == 1 {
            2
        } else {
            3
        };
        let known = Num::from(matches!(statuses, 1 | 2) && effect != 3);
        writeln!(out, "0 {args} {ballot} {statuses} {effect} {known}").unwrap();
    }
    if statuses != 3 {
        return;
    }
    let spare = a - d.iter().sum::<Num>();
    let work = spare + y.iter().map(|k| (b + 1).saturating_sub(*k)).sum::<Num>();
    let good = (0..n).filter(|&i| y[i] <= b).map(|i| 1 << i).sum::<Num>();
    let control = 1 << n;
    for mask in 1usize..=15 {
        let (price, first) = match mask {
            1 | 2 | 4 | 8 => (0, 0),
            3 | 12 => (1, control), // skill known
            5 | 10 => (work, good), // effect known
            6 | 9 => (1, if work == 1 { control + good } else { control }),
            _ => (1 + work, control + good),
        };
        writeln!(out, "1 {args} {mask} {price} {first}").unwrap();
    }
    if n > 2 && !(n == 3 && key(y) == 0 && key(d) == 0) {
        return;
    }
    // At a split, weak sets are feasible exactly up to this pass budget.
    let defects: Vec<_> = (1..control)
        .filter(|f| {
            (0..n)
                .filter(|i| f >> i & 1 == 1)
                .map(|i| y[i])
                .sum::<Num>()
                <= b
        })
        .collect();
    for mut code in 0..3usize.pow(defects.len() as u32) {
        let mut group = vec![(0, 3)];
        for &f in &defects {
            group.push((f, 1 + code % 3));
            code /= 3
        }
        let mut addr = 0;
        let mut proj = 0;
        for &(f, m) in &group {
            addr |= m << (2 * (control - 1 - f));
            proj |= if f == 0 { m << 2 } else { m };
        }
        let left = column(n, b, y, spare, &group, 0);
        let right = column(n, b, y, spare, &group, 1);
        writeln!(
            out,
            "2 {args} {addr} {proj} {left} {right} {}",
            1 + left.max(right)
        )
        .unwrap();
    }
}
fn main() {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for n in 0..=3 {
        let limit = if n == 3 { 1 } else { 2 };
        for b in 0usize..=limit {
            for a in 0usize..=limit {
                for k in 0..(a + 2).pow(n) {
                    let no = digits(k, n as usize, a + 2);
                    for l in 0..(b + 2).pow(n) {
                        record(&mut out, a, b, &digits(l, n as usize, b + 2), &no)
                    }
                }
            }
        }
    }
    record(&mut out, 1, 1, &[2, 2, 2, 1], &[0, 0, 0, 1]);
    out.flush().unwrap()
}

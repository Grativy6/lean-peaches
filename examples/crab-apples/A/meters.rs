use std::collections::HashMap;
use std::io::{self, BufRead};
fn power(mut x: u128, mut b: u128, m: u128) -> u128 {
    let mut y = 1;
    while b > 0 {
        if b & 1 == 1 {
            y = y * x % m
        }
        x = x * x % m;
        b /= 2;
    }
    y
}
// Keep the unit and the exponent separately through all divisions.
// Pair subset weights into entries of row n+1.
fn prefix(n: u128, k: u128, p: u128, d: u32) -> u128 {
    let m = p.pow(d);
    let phi = m - m / p;
    let mut u = 1;
    let mut e = 0i32;
    let mut sum = 1 - k % 2;
    for j in 1..=k.min(n + 1) {
        let mut a = n + 2 - j;
        let mut b = j;
        while a % p == 0 {
            e += 1;
            a /= p
        }
        while b % p == 0 {
            e -= 1;
            b /= p
        }
        assert!(e >= 0);
        u = u * (a % m) % m * power(b, phi - 1, m) % m;
        if j % 2 == k % 2 && e < (d as i32) {
            sum = (sum + u * p.pow(e as u32)) % m
        }
    }
    sum
}
fn pascal(m: u128, k: usize) -> Vec<u128> {
    let end = if k == 17 && m == 42 { 42380 } else { 2048 };
    let mut row = vec![0; k + 1];
    row[0] = 1;
    let mut sums = vec![];
    for _ in 0..end {
        sums.push(row.iter().sum::<u128>() % m);
        for j in (1..=k).rev() {
            row[j] = (row[j - 1] + row[j]) % m
        }
    }
    sums
}
fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b)
    }
    a
}
fn menu(mask: u128) -> Vec<u128> {
    let mut step = 1u128;
    let mut i = 0;
    for m in 20..=34 {
        let period = m / gcd(420, m);
        if period == 1 {
            continue;
        }
        if (mask >> i) & 1 == 1 {
            step = step / gcd(step, period) * period
        }
        i += 1;
    }
    let mut t = 1;
    let mut actual = 0;
    for j in 1..=7 {
        t = t * (29 - j) / j;
        if j % 2 == 1 {
            actual += t
        }
    }
    let first = actual - (actual - 888031) / step * step;
    let last = actual + (1332044 - actual) / step * step;
    vec![
        1 + (last - first) / step,
        first,
        last,
        (step >= 444014) as u128,
    ]
}
fn main() {
    let id: u32 = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut sums = HashMap::new();
    for line in io::stdin().lock().lines() {
        let q: Vec<u128> = line
            .unwrap()
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        let row: Vec<u128> = match id {
            87 => {
                let m = q[0];
                let k = q[1] as usize;
                let n = q[2] as usize;
                let a = sums.entry((m, k)).or_insert_with(|| pascal(m, k));
                (n..n + k)
                    .map(|j| u128::from(a[j] == a[j + q[3] as usize]))
                    .collect()
            }
            88 => {
                let k = q[0];
                let b = q[1];
                let d = q[2] as u32;
                let bases = [2u128, 17, 19, 29, 37, 43, 113];
                let mut r: Vec<_> = bases.iter().map(|&p| prefix(q[3], k, p, d)).collect();
                r.extend(bases.iter().map(|p| power(2, b, p.pow(d))));
                r.push(power(2, b, 67));
                r.extend((0..67).map(|x| prefix(x, k, 67, 1)));
                r
            }
            89 => {
                let d = q[0] as u32;
                let a = prefix(q[1], 16, 19, d);
                let b = power(2, 1031, 19u128.pow(d));
                vec![a, b, u128::from(a == b)]
            }
            91 => {
                let d = q[0] as u32;
                let m = 17u128.pow(d);
                let n = q[1];
                let a = (prefix(n, 16, 17, d) + m - power(2, 72761, m)) % m;
                let scaled = a * (1..=16).product::<u128>() * 65536 % m;
                let z = (2 * n + m - 13) % m;
                // Sixteen.lean, in increasing degree. 16254 is the residue of
                // the next integer above the square-root witness of ControlPath.
                let tape = [
                    3764683449368576u128,
                    370199211540480,
                    18649572966400,
                    724020756480,
                    25276317696,
                    880803840,
                    9175040,
                    0,
                    65536,
                ];
                let fit = tape
                    .iter()
                    .enumerate()
                    .map(|(j, &c)| c * power(z, j as u128, m))
                    .sum::<u128>()
                    % m;
                let diff = (m + fit - 16254 % m) % m;
                vec![scaled, diff, u128::from(diff == 0 && scaled == 0)]
            }
            93 => {
                let k = q[0] as usize;
                let a = q[1] as u32;
                let n = q[2] as usize;
                let t = q[3];
                let m = 1u128 << (2 * a + 3);
                let step = 1usize << (k.ilog2() + a);
                let v = sums.entry((m, k)).or_insert_with(|| pascal(m, k));
                let x = v[n];
                let y = v[n + step];
                let z = v[n + t as usize * step];
                let f = (x + t * (m + y - x)) % m;
                vec![x, y, f, z, (z + m - f) % m]
            }
            99 => menu(q[0]),
            _ => unreachable!(),
        };
        println!(
            "{}",
            row.iter()
                .map(u128::to_string)
                .collect::<Vec<_>>()
                .join(" ")
        );
    }
}

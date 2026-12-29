// Quotient and remainder of a*b/m via binary long division.
fn divide(a: u128, b: u128, m: u128) -> (u128, u128) {
    let (mut q, mut r) = (0, 0);
    for j in (0..128).rev() {
        r = 2 * r + ((b >> j) & 1) * a;
        q = 2 * q + r / m;
        r %= m;
    }
    (q, r)
}
fn inv(z: u128) -> u128 {
    assert_eq!(z & 1, 1);
    let mut y = 1u128;
    for _ in 0..7 {
        y = y.wrapping_mul(2u128.wrapping_sub(z.wrapping_mul(y)))
    }
    y
}
fn moment(a: u128, x: u128) -> u128 {
    let (mut w, mut s, mut v) = (1u128, 0u128, 0u32);
    for j in 0..=x.min(70) {
        if j > 0 {
            let f = x - j + 1;
            let (r, t) = (f.trailing_zeros(), j.trailing_zeros());
            v = v + 1 + r - t;
            w = w
                .wrapping_mul(f >> r)
                .wrapping_mul(inv(j >> t))
                .wrapping_neg();
        }
        let d = a - j;
        let y = d.trailing_zeros();
        s = s.wrapping_add(
            w.wrapping_mul(inv(d >> y))
                .checked_shl(v + 7 - y)
                .unwrap_or(0),
        );
    }
    s
}
fn lift(a: u128, b: u128, n: u128) -> u128 {
    let h = (1 << n) - (1 << 40) + a;
    let mut x = match (a, b) {
        (138, 0) => 518222,
        (138, 1) => 6203,
        (394, 0) => 122318,
        (394, 1) => 402363,
        (650, 0) => 234062,
        (650, 1) => 290875,
        _ => panic!(),
    };
    for e in 19..62 {
        let candidate = x | (1u128 << e);
        if moment(h, candidate).trailing_zeros() >= e + 6 {
            x = candidate
        }
    }
    assert!(moment(h, x).trailing_zeros() >= 67);
    x
}
fn defect(k: usize, p: u128) -> u128 {
    // Interpolate the cleared sum. Multiplication by X-j appends one term.
    let times = |v: &[u128], j: usize| {
        let mut a = vec![0; v.len() + 1];
        for (i, &x) in v.iter().enumerate() {
            a[i] = (a[i] + x * (p - j as u128 % p)) % p;
            a[i + 1] = x;
        }
        a
    };
    let mut poly = vec![1];
    let mut basis = vec![0, 1];
    let mut choose = 1;
    let mut sign = 1;
    for j in 1..=k {
        choose = choose * (k + 1 - j) / j;
        sign = sign * (p - 2) % p;
        poly = times(&poly, j);
        for (t, x) in poly.iter_mut().zip(&basis) {
            *t = (*t + (*x) * sign * choose as u128) % p
        }
        basis = times(&basis, j);
    }
    // Nullity of the Sylvester map, keeping the nominal derivative degree.
    let n = 2 * k - 1;
    let mut rows = vec![vec![0; n]; n];
    for i in 0..k - 1 {
        rows[i][i..i + k + 1].copy_from_slice(&poly)
    }
    for i in 0..k {
        for j in 1..=k {
            rows[k - 1 + i][i + j - 1] = poly[j] * (j as u128) % p
        }
    }
    let mut rank = 0;
    for col in 0..n {
        let Some(pivot) = (rank..n).find(|&r| rows[r][col] != 0) else {
            continue;
        };
        rows.swap(pivot, rank);
        for i in rank + 1..n {
            let a = rows[rank][col];
            let b = rows[i][col];
            for j in col..n {
                rows[i][j] = (a * rows[i][j] + (p - b) * rows[rank][j]) % p;
            }
        }
        rank += 1;
    }
    (n - rank) as u128
}
fn solve(study: u32, q: &[u128]) -> Vec<u128> {
    let n = q[0];
    match study {
        13 => {
            let period = 1 << 83;
            let (z, r) = divide(598566371486443418719064, n, period);
            let min = z + (r != 0) as u128 - 831;
            let (base, _) = divide(61890312227474923184, n, 10u128.pow(21));
            let (gain, tail) = divide(8185976273242389036924928, n, period);
            let fee = 831 * 10u128.pow(21);
            vec![
                min,
                base,
                (gain > fee || gain == fee && tail > 0) as u128,
                (min > base) as u128,
            ]
        }
        14 => {
            let mut v = vec![0, 0];
            for j in 0..n {
                let place = (q[1] >> j ^ 58).trailing_zeros() as u128 + j + 1;
                if place <= n {
                    v[(place & 1) as usize] = 1;
                    v.push(place)
                } else {
                    v.push(0)
                }
            }
            v
        }
        15 => {
            let x = lift(n, q[1], q[2]);
            let y = lift(n, q[1], q[2] + 1);
            vec![x, y, (x ^ y).trailing_zeros() as u128]
        }
        119 => vec![defect(n as usize, q[1])],
        148 => {
            let c = divide(1574122160956548404568, n, 1 << 83).0 + 74;
            let sub = (n >> 74) - ((n + ((1u128 << 77) - 1)) >> 77);
            let x = c - sub;
            let safe = (n - 1) / 6144;
            vec![c, sub, x, (x <= safe) as u128, (c <= safe) as u128]
        }
        _ => panic!(),
    }
}
fn main() {
    use std::io::{self, BufRead, Write};
    let study: u32 = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let q: Vec<u128> = line
            .unwrap()
            .split_whitespace()
            .map(|t| t.parse().unwrap())
            .collect();
        let answer = solve(study, &q);
        writeln!(
            out,
            "{}",
            answer
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(" ")
        )
        .unwrap();
    }
}

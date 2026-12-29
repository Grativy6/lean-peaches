use std::io::{self, BufRead};
fn word(k: usize, b: u32) -> Vec<usize> {
    let mut row = vec![0; k + 1];
    row[0] = 1;
    let mask = (1 << b) - 1;
    let length = 1 << (b + k.ilog2());
    (0..length)
        .map(|_| {
            let x = row.iter().sum::<usize>() & mask;
            for j in (1..=k).rev() {
                row[j] = (row[j] + row[j - 1]) & mask;
            }
            x
        })
        .collect()
}
fn period(w: &[usize]) -> usize {
    let n = w.len();
    let mut len = vec![0; n];
    for i in 1..n {
        let mut j = len[i - 1];
        while j > 0 && w[i] != w[j] {
            j = len[j - 1]
        }
        len[i] = j + usize::from(w[i] == w[j]);
    }
    let d = n - len[n - 1];
    if n % d == 0 {
        d
    } else {
        n
    }
}
fn width(n: usize) -> i64 {
    if n == 0 {
        -1
    } else {
        n.next_power_of_two().ilog2() as i64
    }
}
fn visible() -> Vec<(usize, Vec<Vec<i64>>)> {
    (1..=10)
        .map(|b| {
            let a = word(16, b);
            let p = period(&a);
            let mut groups = vec![vec![]; 1 << b];
            for j in 0..p {
                groups[a[j]].push(j as i64);
            }
            (p, groups)
        })
        .collect()
}
fn classes() -> Vec<Vec<i64>> {
    let a = word(7, 9);
    assert_eq!(period(&a), 2048);
    let mut prefix = vec![0; 4096];
    for (n, &x) in a.iter().enumerate() {
        if x == 0 {
            for j in 0..=11 {
                let d = 1 << j;
                prefix[d + n % d] += 1;
            }
        }
    }
    (0..2048)
        .map(|n| {
            let mut r = vec![a[n] as i64, a[(n + 1) % 2048] as i64, -1, -1];
            if a[n] == 0 {
                let bits = (0..=11)
                    .find(|j| {
                        let d = 1 << j;
                        prefix[d + n % d] * d == 2048
                    })
                    .unwrap();
                r[2] = bits;
                r[3] = (n % (1 << bits)) as i64;
            }
            r
        })
        .collect()
}
fn split() -> Vec<Vec<i64>> {
    let a = word(14, 12);
    assert_eq!(period(&a), 32768);
    let mut c = vec![0; 4096];
    let mut first = vec![0; 2048];
    for (n, v) in a.into_iter().enumerate() {
        c[v] += 1;
        if n < 16384 {
            first[v % 2048] += 1;
        }
    }
    (0..2048)
        .map(|n| {
            [first[n], c[n], c[n + 2048]]
                .into_iter()
                .flat_map(|u| [u as i64, width(u)])
                .collect()
        })
        .collect()
}

fn cubic(n: u128) -> u128 {
    1 + (n * n * n + 5 * n) / 6
}
// On a fixed progression four consecutive values determine all differences
// of a cubic. A residue common to those four is common to the whole branch.
fn classify(a: u128, h: u128, m: u128, y: u128) -> usize {
    let residual = |x| (m + cubic(x) % m - y) % m;
    let r = residual(a);
    if h == 2 * m {
        return usize::from(r == 0);
    }
    let diff = (1..=3).fold(0, |u, j| u | (r ^ residual(a + j * h)));
    let shared = diff.wrapping_neg() & diff;
    if diff == 0 {
        return if r == 0 { (2 * m / h) as usize } else { 0 };
    }
    if r % shared != 0 {
        return 0;
    }
    classify(a, 2 * h, m, y) + classify(a + h, 2 * h, m, y)
}
fn histories(b: usize) -> Vec<i64> {
    let mut z = 1u128;
    for j in 0..b {
        if (3 * z * z + 5) % (1 << (j + 4)) != 0 {
            z += 1 << (j + 2);
        }
    }
    let m = 1u128 << b;
    assert_eq!((3 * z * z + 5) % (8 * m), 0);
    let v = cubic(z) % m;
    let mut result = vec![];
    for y in [v, (2 + m - v) % m, 378 % m] {
        let n = classify(0, 1, m, y);
        result.extend([y as i64, n as i64, width(n)]);
    }
    result
}
fn profile(k: usize, b: u32) -> Vec<i64> {
    let w = word(k, b);
    (0..=b)
        .map(|d| {
            w[..1 << (d + k.ilog2())]
                .iter()
                .filter(|&&x| x % (1 << d) == 0)
                .count() as i64
        })
        .collect()
}
fn main() {
    let id = std::env::args().nth(1).unwrap().parse::<usize>().unwrap();
    let look = if id == 92 { visible() } else { vec![] };
    let data = match id {
        94 => classes(),
        95 => split(),
        124 => vec![profile(46, 14)],
        125 => vec![profile(11, 12), profile(14, 12), profile(46, 12)],
        _ => vec![],
    };
    for line in io::stdin().lock().lines() {
        let q: Vec<usize> = line
            .unwrap()
            .split_whitespace()
            .map(|t| t.parse().unwrap())
            .collect();
        let b = q[0];
        let out = match id {
            92 => {
                let (p, groups) = &look[b - 1];
                let g = &groups[q[1]];
                let mut a = vec![*p as i64, width(*p), width(g.len()), g.len() as i64];
                a.extend(g);
                a
            }
            94 | 95 => data[b].clone(),
            96 => histories(b),
            124 => {
                let w = &data[0];
                vec![
                    w[b],
                    w[b + 1],
                    2 * w[b] - w[b + 1],
                    ((b ^ (b >> 1)) & 1) as i64,
                ]
            }
            125 => {
                let mut a = vec![];
                let mut flags = vec![];
                for c in &data {
                    let mut bad = false;
                    for r in 0..3 {
                        a.extend([c[r + 9], c[r + 10]]);
                        for s in 0..r {
                            bad |= q[r] == q[s] && c[r + 9] == c[s + 9] && c[r + 10] != c[s + 10]
                        }
                    }
                    flags.push(bad as i64)
                }
                a.extend(flags);
                a
            }
            _ => unreachable!(),
        };
        println!(
            "{}",
            out.iter().map(i64::to_string).collect::<Vec<_>>().join(" ")
        );
    }
}

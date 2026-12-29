mod series;
use series::Series;

fn loss(k: u64) -> u64 {
    Series::new(k).gap(k)
}
fn solve(study: u32, q: &[u64]) -> Vec<i64> {
    let k = q[0];
    match study {
        11 => {
            let b = 16 + (k << 1);
            vec![
                b as i64,
                loss(b) as i64,
                Series::new(b).cut(10, 7)[3] as i64,
            ]
        }
        12 => {
            let mut mask = 0u64;
            for r in [14u64, 27, 46, 91, 110, 123] {
                let delta = (128 + r - k % 128) % 128;
                if delta < 45 {
                    mask |= 1 << delta
                }
            }
            vec![
                mask.trailing_zeros() as i64,
                mask.count_ones() as i64,
                mask as i64,
                if k == 6063 {
                    (k..k + 44).map(loss).sum::<u64>() as i64
                } else {
                    -1
                },
            ]
        }
        116 => {
            // Merge neighbouring cylinders, then remove the three final slivers
            // excluded by the 29-key rule but covered in StripeTable.
            let disk = match k % 128 {
                14 | 27 | 46 | 91 | 110 | 123 => Some((10, 7)),
                59 | 78 if matches!(k % 512, 187 | 206 | 315 | 334) => Some((138, 8)),
                _ if matches!(k % 2048, 1012 | 1053) || k % 4096 == 29 => Some((18, 12)),
                _ if k % 8192 == 78 => Some((138, 10)),
                _ if k % 1024 == 443 || matches!(k % 2048, 462 | 974) => Some((394, 9)),
                _ if k % 1024 == 571 || matches!(k % 2048, 1102 | 1614) => Some((138, 9)),
                _ if k % 4096 == 1486 => Some((394, 10)),
                _ if k % 8192 == 1998 => Some((906, 10)),
                _ if k == 2036 => Some((4114, 13)),
                _ => None,
            };
            if let Some((a, d)) = disk {
                let narrow = match a {
                    18 if k % 2048 == 1012 => k % 4096 == 1012,
                    18 if k % 2048 == 1053 => k == 1053,
                    394 if d == 10 => k == 1486,
                    _ => true,
                };
                vec![narrow as i64, 1, Series::new(k).cut(a, d)[3] as i64]
            } else {
                vec![0, 0, -1]
            }
        }
        122 => {
            let old = loss(k);
            let u = k - old - (k & 1);
            let m = q[1];
            let step = 1 << m;
            let mut bill = 0;
            let mut ok = true;
            let mut ds = vec![];
            for y in (k + step..=k + (step << (m / 3))).step_by(step as usize) {
                let delta = loss(y) as i64 - old as i64;
                let charge = delta.max(0) as u64 / 2;
                bill += charge;
                ok &= delta == (2 * charge) as i64 && charge <= u;
                ds.push(delta);
            }
            ok &= bill <= u * (3 * k).saturating_sub(1);
            let mut row = vec![old as i64, u as i64, bill as i64, ok as i64];
            row.extend(ds);
            row
        }
        146 => {
            let f = Series::new(k);
            let mut holes = vec![];
            let mut missing = 0;
            let mut todo = vec![(0, 0, k)];
            while let Some((a, d, n)) = todo.pop() {
                if n <= 1 {
                    continue;
                }
                let [_, l, r, drop] = f.cut(a, d);
                if drop != 0 {
                    holes.push((a, d));
                    missing += drop;
                }
                for (c, v) in [(a, l), (a + (1 << d), r)] {
                    let floor = (k as i64 - c as i64) >> (d + 1);
                    todo.push((c, d + 1, u64::try_from(floor + v as i64).unwrap()));
                }
            }
            holes.sort();
            let mut row = vec![
                matches!(k & 31, 14 | 27) as i64,
                (k - missing) as i64,
                missing as i64,
                holes.len() as i64,
            ];
            for (a, d) in holes {
                row.extend([a as i64, d as i64])
            }
            row
        }
        _ => panic!(),
    }
}
fn main() {
    use std::io::{self, BufRead, Write};
    let study: u32 = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let q: Vec<u64> = line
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

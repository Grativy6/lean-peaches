mod wide;
use wide::Lens;
const LONG: u128 = 1082027908414798;
const LOW: u128 = 26496745749838;
fn explore(k: u128, a: u128, d: u32, t: u32, census: &mut [u128; 2], out: &mut Vec<(u128, u128)>) {
    if t == 0 {
        out.push((k, a));
        return;
    }
    for u in 0..4 {
        let x = k | (u << (2 * d - 9));
        let f = Lens::new(x);
        let l = f.reading(a, d + 1);
        let r = f.reading(a + (1 << d), d + 1);
        match (l, r) {
            (1, 1) | (2, 2) => census[(l - 1) as usize] += 1 << (2 * t - 2),
            (1, 3) => explore(x, a + (1 << d), d + 1, t - 1, census, out),
            (3, 1) => explore(x, a, d + 1, t - 1, census, out),
            _ => panic!("unexpected path"),
        }
    }
}
fn solve(study: u32, q: &[u128]) -> Vec<u128> {
    let k = q[0];
    match study {
        109 => {
            let n = LONG + k * (1 << 53);
            let f = Lens::new(n);
            let a = f.split(138, 8)[3];
            let b = f.split(99, 54)[3];
            let stride = 2 * n;
            let w = (n.ilog2() as u128 + 3) * n;
            vec![n, a, b, n - a - b, (3 * stride + 2) * w + 4 * stride + 2]
        }
        112 => Lens::new(k).split(138, q[1] as u32).to_vec(),
        113 => {
            let mut c = [0, 0];
            let mut live = Vec::new();
            explore(k, 138, 8, q[1] as u32, &mut c, &mut live);
            live.sort_unstable();
            let mut v = vec![c[0], c[1], live.len() as u128];
            for (w, p) in live {
                v.extend([w, p])
            }
            v
        }
        114 => {
            let mirror = 137u128.wrapping_sub(k) & 511;
            let x = Lens::new(k).split(138, 8)[3];
            let y = Lens::new(mirror).split(138, 8)[3];
            vec![mirror, x, y, (x != y) as u128]
        }
        115 => {
            let d = q[1] as u32;
            let mate = (k + (1 << d) - q[2] - 1) & ((1 << d) - 1);
            let mut v = vec![mate];
            for x in [q[2], mate] {
                v.extend(Lens::new(x).split(k, d))
            }
            v
        }
        117 => {
            let n = LOW + k * 70368744177664;
            let f = Lens::new(n);
            let mut v = vec![n];
            for (a, d) in [(52993491499677, 47), (99, 49), (99, 54)] {
                v.extend(f.split(a, d))
            }
            v
        }
        118 => {
            let d = q[1] as u32;
            let f = Lens::new(k);
            let mut first = 8;
            while f.reading(138, first + 1) == 3 {
                first += 1;
                assert!(first < 14)
            }
            assert_eq!(f.split(138, first), [3, 2, 2, 0]);
            let direct = f.split(138, d)[3];
            let right = f.split((1 << d) + 138, d + 1)[3];
            let units = if d == 70 { 64 } else { 256 };
            vec![first as u128, direct, right, units * ((direct + right) / 2)]
        }
        120 => {
            let f = Lens::new(LONG);
            let [_, l, r, c] = f.split(k, 54);
            assert!(k <= LONG && LONG < 1 << 54);
            vec![
                l + r - 1 + c,
                l,
                r - 1,
                f.split(138, 8)[3],
                f.split(99, 54)[3],
            ]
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

//! Predict the received answers by index in an occupied row. Reconstruct
//! candidate histories and possible fault counts directly from each path.
use std::collections::BTreeSet;
use std::io::{self, Write};
type N = usize;
fn alive(i: N, b: N) -> u128 {
    let h = [1, 16, 32][i];
    let k = 65 - h;
    let mut mask = 0;
    for j in 0..66 {
        if h == j || k == j {
            continue;
        }
        let ix = j - N::from(j > h) - N::from(j > k);
        if !(b..b + 17).contains(&ix) {
            mask |= 1 << j
        }
    }
    mask
}
fn bit(m: u128, j: N) -> N {
    ((m >> j) & 1) as N
}
fn protected(s: u128) -> N {
    2 * bit(s, 16) + bit(s, 49)
}
fn code(path: &[N]) -> (N, N, N) {
    let mut qs = 0;
    let mut replies = 0;
    let mut asked = 0u128;
    for (j, v) in path.iter().enumerate() {
        qs += (*v / 2) * 67usize.pow(j as u32);
        replies |= (v % 2) << j;
        let mark = 1u128 << (v / 2);
        assert_eq!(asked & mark, 0);
        asked |= mark;
    }
    (qs, replies, asked.count_ones() as N)
}
fn follow(group: N, path: &[N]) -> N {
    // 66, 67 and 68 are the three stop outcomes A, B and C.
    let n = path.len();
    if group == 0 {
        return 67;
    }
    if group == 3 {
        if n < 2 {
            return [1, 64][n];
        }
        if path[0] % 2 == path[1] % 2 {
            return 66 + 2 * (path[0] % 2);
        }
        // Choose the first test that bisects the remaining prefix lengths.
        let mut options = 0x7fffu16;
        for e in &path[2..] {
            let j = e / 2;
            let v = match j {
                18..=30 => j - 16,
                35..=47 => j - 34,
                _ => panic!(),
            };
            let lower = (1u16 << v) - 1;
            options &= if (e % 2) == (v % 2) { lower } else { !lower };
        }
        assert_ne!(options, 0);
        let first = options.trailing_zeros() as N;
        if options.count_ones() == 1 {
            return 66 + 2 * (first % 2);
        }
        let pivot = first + options.count_ones() as N / 2;
        return if pivot % 2 == 1 {
            34 + pivot
        } else {
            16 + pivot
        };
    }
    let ask = |j: N| if group == 1 { j } else { 65 - j };
    if n < 2 {
        return ask([33, 64][n]);
    }
    if path[0] % 2 != path[1] % 2 {
        return if path[1] % 2 == 1 { 68 } else { 66 };
    }
    if n == 2 {
        return ask(18);
    }
    if n == 3 {
        return ask(if path[2] % 2 == 1 { 32 } else { 1 });
    }
    if path[2] % 2 == path[3] % 2 {
        66
    } else {
        68
    }
}

fn possible(g: N, path: &[N], data: &[u128]) -> Vec<(N, N)> {
    let mut list = Vec::new();
    for (u, &s) in data.iter().enumerate() {
        if protected(s) != g {
            continue;
        }
        let errors = path.iter().filter(|&&v| bit(s, v / 2) != v % 2).count();
        if errors <= 1 {
            list.push((u, if errors == 1 { 1 } else { 65 - path.len() }))
        }
    }
    list
}
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let data: Vec<u128> = (0..144).map(|u| alive(u / 48, u % 48)).collect();
    let mut trace = BTreeSet::new();
    for (u, &s) in data.iter().enumerate() {
        for w in 0..=66 {
            if w == 16 || w == 49 {
                continue;
            }
            let group = protected(s);
            let burned = s ^ (1u128 << w);
            let mut path = vec![];
            loop {
                assert!(path.len() <= 6);
                trace.insert((group, path.clone()));
                let j = follow(group, &path);
                if j >= 66 {
                    let (word, bits, n) = code(&path);
                    let candidates = possible(group, &path, &data);
                    assert!(candidates.iter().all(|(a, _)| a / 48 == j - 66));
                    writeln!(
                        out,
                        "0 {} {} {w} 0 0 {group} {n} {word} {bits} {} {}",
                        u / 48,
                        u % 48,
                        j - 66,
                        candidates.len()
                    )?;
                    break;
                }
                path.push(2 * j + bit(burned, j));
            }
        }
    }
    for (g, path) in trace {
        let (word, bits, n) = code(&path);
        let options = possible(g, &path, &data);
        let mask = options.iter().fold(0, |m, (u, _)| m | (1usize << (u / 48)));
        let size: N = options.iter().map(|(_, c)| *c).sum();
        writeln!(
            out,
            "1 {g} {n} {word} {bits} 0 {mask} {} {} {} {size} {}",
            options[0].0,
            options.last().unwrap().0,
            options.len(),
            follow(g, &path)
        )?;
    }
    let mask = |a: &[N]| a.iter().fold(0u128, |w, i| w | (1u128 << i));
    let core = mask(&[1, 64, 32, 33]);
    let line = (0..7).fold(0u128, |v, i| v | mask(&[18 + 2 * i, 35 + 2 * i]));
    let plan = [
        0,
        core | mask(&[18]),
        core | mask(&[47]),
        line | mask(&[1, 64]),
    ];
    for i in 0..144 {
        let g = protected(data[i]);
        for j in (i / 48 + 1) * 48..144 {
            if protected(data[j]) != g {
                continue;
            }
            let v = data[i] ^ data[j];
            writeln!(
                out,
                "2 {} {} {} {} 0 {g} {} {} {} {} {}",
                i / 48,
                i % 48,
                j / 48,
                j % 48,
                v as u32,
                (v >> 32) as u32,
                v >> 64,
                (v & (line | core)).count_ones(),
                (v & plan[g]).count_ones()
            )?
        }
    }
    out.flush()
}

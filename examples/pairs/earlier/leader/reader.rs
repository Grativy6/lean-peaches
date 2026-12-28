//! Count possible worlds by roles. Build code classes by subsets, not words.
use std::io::{self, Write};

fn arc(n: u32, i: u32, d: u32) -> u32 {
    (0..d).map(|x| 1 << ((i + x) % n)).sum()
}
fn vote_rows(n: u32, r: u32, out: &mut impl Write) {
    let h = n + 1 - r;
    for k in 1..r {
        let yes = 3u32.pow(k) * ((1 << (r - k)) - 1);
        for i in 0..n {
            let fi = arc(n, i, k);
            let hi = arc(n, i + k, r - k);
            for j in i + 1..n {
                let fj = arc(n, j, k);
                let hj = arc(n, j + k, r - k);
                let pairs = 3u32.pow((fi & fj).count_ones())
                    * ((1 << (hi & fj).count_ones()) - 1)
                    * ((1 << (hj & fi).count_ones()) - 1);
                let d = j - i;
                let mismatch = u32::from(d < h) + 2 * u32::from(n - d < h);
                writeln!(out, "0 {n} {r} {k} {i} {j} {yes} {pairs} {mismatch}").unwrap();
            }
        }
    }
}
fn partitions(rest: u32, bag: &mut Vec<u32>, emit: &mut impl FnMut(&[u32])) {
    if rest == 0 {
        emit(bag);
        return;
    }
    let leader = 1 << rest.trailing_zeros();
    let tail = rest ^ leader;
    let mut pick = tail;
    loop {
        bag.push(pick | leader);
        partitions(tail ^ pick, bag, emit);
        bag.pop();
        if pick == 0 {
            break;
        }
        pick = (pick - 1) & tail;
    }
}
fn describe(n: u32, bag: &[u32]) -> (u32, Vec<u32>) {
    let mut word = 0;
    let mut counts = Vec::new();
    for i in 0..n {
        let j = bag.iter().position(|s| s >> i & 1 == 1).unwrap();
        word += (j as u32) * 10u32.pow(i);
        counts.push(bag[j].count_ones());
    }
    (word, counts)
}
fn main() {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for n in 2..=9u32 {
        let all = (1 << n) - 1;
        for r in 2..=n {
            vote_rows(n, r, &mut out);
            let h = n + 1 - r;
            let w = if 2 * h > n { n } else { h };
            let cap = n / h;
            let a = n.div_ceil(w);
            let b = n.div_ceil(cap);
            let mut good_a = Vec::new();
            let mut good_b = Vec::new();
            // A pair blocks the vote code if far; a near pair blocks the review code.
            let mut near = vec![0; n as usize];
            for i in 0..n {
                near[i as usize] = (arc(n, i, h) | arc(n, i + n + 1 - h, h)) ^ (1 << i);
            }
            partitions(all, &mut vec![], &mut |bag| {
                let (word, counts) = describe(n, bag);
                let mut vote = true;
                let mut seat = true;
                for &cell in bag {
                    for i in 0..n {
                        if cell >> i & 1 == 0 {
                            continue;
                        }
                        let others = cell ^ (1 << i);
                        let close = others & near[i as usize];
                        if close != others {
                            vote = false
                        }
                        if close != 0 {
                            seat = false
                        }
                    }
                }
                let size = bag.len() as u32;
                let least = counts.iter().min().unwrap();
                let most = counts.iter().max().unwrap();
                writeln!(
                    out,
                    "1 {n} {r} {word} 0 0 {size} {least} {most} {} {}",
                    vote as u8, seat as u8
                )
                .unwrap();
                if size == a && vote {
                    good_a.push((word, counts.clone()))
                }
                if size == b && seat {
                    good_b.push((word, counts))
                }
            });
            for (x, ac) in &good_a {
                for (y, bc) in &good_b {
                    let mut allowed = 0;
                    let mut mix = 0;
                    let mut at_risk = 0;
                    for (i, (p, q)) in ac.iter().zip(bc).enumerate() {
                        allowed += p * q;
                        mix += (p - 1) * (q - 1);
                        if *p > 1 && *q > 1 {
                            at_risk |= 1 << i
                        }
                    }
                    writeln!(
                        out,
                        "2 {n} {r} {x} {y} 0 {} {} {mix} {at_risk}",
                        a * b - n,
                        n * n - allowed
                    )
                    .unwrap()
                }
            }
            let minimum = if h < 2 || cap < 2 {
                0
            } else {
                n - u32::from(n % h == 1) - u32::from(n % cap == 1)
            };
            for m in 1..=n {
                let floor = if m < a { 0 } else { n / m };
                writeln!(out, "3 {n} {r} {m} 0 0 {a} {b} {floor} {minimum}").unwrap()
            }
        }
    }
    out.flush().unwrap();
}

use std::collections::{BTreeSet, HashMap};
use std::io::{self, BufRead};

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b)
    }
    a
}
fn pascal(n: usize) -> Vec<u128> {
    let mut r = vec![0; n + 1];
    r[0] = 1;
    for j in 1..=n {
        for k in (1..=j).rev() {
            r[k] += r[k - 1];
        }
    }
    r
}
fn small(id: u32, q: &[usize]) {
    if id == 69 {
        let s = q[0];
        let p = q[1];
        let g = (p * q[2]) as u128;
        let row = pascal(p + s - 1);
        if gcd(row[s - 1], g) != 1 {
            println!("0");
            return;
        }
        let a = match s {
            1 => 1,
            2 | 3 => 3,
            4..=6 => 6,
            7..=12 => 12,
            13..=18 => 18,
            _ => 28,
        };
        let b = if s == 2 {
            2
        } else if s == 3 {
            6
        } else {
            a
        };
        let tag = |i| match i {
            1..=3 => 0,
            6 => 1,
            12 => 2,
            18 => 3,
            28 => 4,
            _ => unreachable!(),
        };
        println!(
            "1 {a} {} {} {b} {} {}",
            gcd(g, row[a]),
            tag(a),
            gcd(g, row[b]),
            if b < 7 { 0 } else { tag(b) - 1 }
        );
    } else {
        let p = q[0];
        let d = q[1];
        let g = q[2] as u128;
        let row = pascal(p + d);
        let found = (1..p + d).find(|&j| g % p as u128 == 0 && row[j] % p as u128 == 0);
        let a = gcd(row[d], g);
        let b = gcd(row[d + 1], g);
        println!(
            "{} {a} {b} {}",
            found.map_or(-1, |j| j as i32),
            b / gcd(a, b)
        );
    }
}
fn order(mut n: usize, p: usize) -> usize {
    let mut sum = 0;
    while n > 0 {
        n /= p;
        sum += n
    }
    sum
}
fn columns(n: usize) -> HashMap<usize, Vec<bool>> {
    let mut sieve = vec![true; n + 1];
    let mut out = HashMap::new();
    for p in 2..=n {
        if !sieve[p] {
            continue;
        }
        for m in (2 * p..=n).step_by(p) {
            sieve[m] = false;
        }
        let v = order(n, p);
        out.insert(
            p,
            (0..n).map(|a| v > order(a, p) + order(n - a, p)).collect(),
        );
    }
    out
}
type Sets = BTreeSet<Vec<usize>>;
fn best(mask: u32, edges: &[(usize, u32)], memo: &mut HashMap<u32, Sets>) -> Sets {
    if mask == 0 {
        return BTreeSet::from([vec![]]);
    }
    if let Some(ans) = memo.get(&mask) {
        return ans.clone();
    }
    let mut chosen = Sets::new();
    let mut size = usize::MAX;
    let bit = 1 << mask.trailing_zeros();
    for &(p, m) in edges {
        if m & bit == 0 {
            continue;
        }
        for mut r in best(mask & !m, edges, memo) {
            r.push(p);
            r.sort_unstable();
            if r.len() < size {
                size = r.len();
                chosen.clear()
            }
            if r.len() == size {
                chosen.insert(r);
            }
        }
    }
    memo.insert(mask, chosen.clone());
    chosen
}
fn masks(q: &[usize], cols: &HashMap<usize, Vec<bool>>) {
    let mut cursor = 3;
    let m = q[2];
    let mut covers: HashMap<usize, u32> = HashMap::new();
    print!("{m}");
    for j in 0..m {
        let end = cursor + 1 + q[cursor];
        let panel = &q[cursor + 1..end];
        assert!(panel.len() <= q[1]);
        let mut primes: Vec<_> = cols
            .iter()
            .filter(|(_, c)| panel.iter().all(|&j| c[j]))
            .map(|(p, _)| *p)
            .collect();
        primes.sort_unstable();
        print!(" {}", primes.len());
        for p in primes {
            print!(" {p}");
            *covers.entry(p).or_default() |= 1 << j;
        }
        cursor = end;
    }
    assert_eq!(cursor, q.len());
    let edges: Vec<_> = covers.into_iter().collect();
    let lists = best((1 << m) - 1, &edges, &mut HashMap::new());
    print!(" {}", lists.len());
    for list in lists {
        print!(" {}", list.len());
        for v in list {
            print!(" {v}")
        }
    }
    println!();
}
// For each subset M of listed primes, compute the number of columns that
// carry p and M. Raising to k counts ordered tuples with repetition.
fn escapes(q: &[usize], cols: &HashMap<usize, Vec<bool>>) {
    let cand = &q[3..];
    let mut table = vec![0i64; 1 << cand.len()];
    for (i, &yes) in cols[&q[2]].iter().enumerate().skip(1) {
        if !yes {
            continue;
        }
        let m = cand
            .iter()
            .enumerate()
            .fold(0, |x, (j, p)| x | ((cols[p][i] as usize) << j));
        table[m] += 1;
    }
    for i in 0..cand.len() {
        let bit = 1 << i;
        for m in 0..table.len() {
            if m & bit == 0 {
                table[m] += table[m + bit];
            }
        }
    }
    let mut missing = 0;
    for (m, x) in table.iter().enumerate() {
        let ways = x.pow(q[1] as u32);
        missing += if m.count_ones() % 2 == 0 { ways } else { -ways };
    }
    assert!(missing >= 0);
    println!("{} {}", table[0], u8::from(missing > 0));
}
fn main() {
    let id = std::env::args().nth(1).unwrap().parse::<u32>().unwrap();
    let cols = columns(match id {
        70 => 118,
        71 => 820,
        69 | 72 => 0,
        _ => unreachable!(),
    });
    for line in io::stdin().lock().lines() {
        let q: Vec<usize> = line
            .unwrap()
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        if cols.is_empty() {
            small(id, &q)
        } else if q[0] == 0 {
            masks(&q, &cols)
        } else {
            escapes(&q, &cols)
        }
    }
}

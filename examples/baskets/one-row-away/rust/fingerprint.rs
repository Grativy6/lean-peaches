//! Invert a shortest manifest for the second-largest row count.
//! The selector's promise is an input, never inferred from shipment size.
//! Decimal subset masks, zero-based receipt indices, rows in numeric mask order.
use std::io::{self, BufRead};

fn natural(token: &str) -> Option<usize> {
    if token.is_empty() || token.len() > 3 || !token.bytes().all(|b| b.is_ascii_digit()) ||
        (token.len() > 1 && token.starts_with('0')) { return None; }
    token.parse().ok()
}

fn solve(line: &str) -> Option<String> {
    let mut args = line.split_ascii_whitespace();
    if args.next()? != "shortest" { return None; }
    let n = natural(args.next()?)?;
    if !(2..=9).contains(&n) { return None; }
    let width = 1usize << n;
    let mut common = width - 1;
    let mut absent = vec![false; width];
    let mut count = 0;
    for token in args.next()?.split(',') {
        let mask = natural(token)?;
        if mask >= width || mask.count_ones() != 2 || absent[mask] { return None; }
        absent[mask] = true;
        common &= mask;
        count += 1;
    }
    if count != n-1 || common == 0 { return None; }
    // For two receipts either endpoint describes both policies. Use the lower.
    let special = 1usize << common.trailing_zeros();
    for bit in (0..n).map(|j| 1usize << j) {
        if bit != special && !absent[bit | special] { return None; }
    }
    let known = match args.next() {
        None => None,
        Some(j) => {
            let (k, value) = (natural(j)?, natural(args.next()?)?);
            if k >= n || value > 1 || args.next().is_some() { return None; }
            Some((1usize << k, value as u8))
        }
    };
    let mut tables = vec![];
    for first in [0u8, 1] {
        let mut grants = vec![0u8; width];
        // Follow a chain that adds the special receipt last. Ordinary singleton
        // changes alternate with each step, then overwrite the isolated exception.
        for v in 1..width {
            let prev = if v & special != 0 { v ^ special } else { v & (v-1) };
            grants[v] = grants[prev] + (first ^ (prev.count_ones() as u8 & 1));
        }
        grants[special] = 1-first;
        if let Some((key, value)) = known {
            if grants[key] != value { continue; }
        }
        tables.push(grants.into_iter().map(|x| char::from(b'0'+x)).collect::<String>());
    }
    tables.sort();
    Some(tables.join(" "))
}

fn main() -> io::Result<()> {
    for raw in io::stdin().lock().lines() {
        let line = raw?;
        match solve(&line) {
            Some(answer) => println!("{answer}"),
            None => println!("invalid"),
        }
    }
    Ok(())
}

//! Each query is a ledger of digits 0,1,2 in packing order, then a zero-based index.
//! Emit one compact reader request for an accepted third state when possible.
use std::io::{self, BufRead};

fn witness(line: &str) -> Option<String> {
    let mut input = line.split_ascii_whitespace();
    let row = input.next()?.as_bytes();
    let i: usize = input.next()?.parse().ok()?;
    let n = row.len();
    if input.next().is_some() || n > 17 || i >= n || row[i] == b'2'
        || row.iter().any(|&x| !(b'0'..=b'2').contains(&x)) {
        return None;
    }
    if row[i] == b'0' && !row[i+1..].contains(&b'2') {
        return Some("robust".into());
    }
    // Use flags and bank from the non-once end and the low bits from the once end.
    let mut flags = 0u32;
    let mut low = 0u32;
    let mut slot = 0;
    for (k,&x) in row.iter().enumerate() {
        if k == i { continue; }
        match x {
            b'1' => flags |= 1 << k,
            b'0' | b'2' => {
                if x == b'2' { low |= 1 << slot; }
                slot += 1;
            }
            _ => unreachable!(),
        }
    }
    let mark = ((flags.count_ones() % 2) << n) | low;
    Some(format!("C {n} {flags} {mark}"))
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!("{}", witness(&line?).unwrap_or_else(|| "invalid".to_owned()));
    }
    Ok(())
}

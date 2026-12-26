//! Sender index i omits a subset of its incident pairs. One input line
//! lists every permitted packet for each i. The courier sees the omitted
//! pair labels, and in public mode also the alternative's position.
//! Output words are masks of distinct possible indices, never draw counts.
use std::collections::BTreeMap;
use std::io::{self, BufRead};

fn number(text: &str) -> Option<u64> {
    if text.is_empty() || text.len()>20 || !text.bytes().all(|b| b.is_ascii_digit()) ||
       (text.starts_with('0') && text.len()>1) { return None }
    text.parse().ok()
}

fn inspect(line: &str) -> Option<String> {
    let mut args = line.split_ascii_whitespace();
    let public = match args.next()? {
        "public" => true,
        "private" => false,
        _ => return None,
    };
    let n = number(args.next()?)?;
    if !(3..=64).contains(&n) {return None}
    let available = u64::MAX >> (64-n);
    let mut owners = BTreeMap::new();
    let mut probes = Vec::new();
    for i in 0..n {
        let index = 1u64 << i;
        let mut outputs = Vec::new();
        for (slot,x) in args.next()?.split(',').enumerate() {
            if slot>=64 {return None}
            let mut bits = number(x)?;
            if (bits & index)!=0 || (bits & !available)!=0 {return None}
            let mut labels = Vec::new();
            while bits!=0 {
                let neighbor = 1u64 << bits.trailing_zeros();
                labels.push(index | neighbor);
                bits ^= neighbor;
            }
            // The low-to-high bit traversal canonicalizes the omitted subsets.
            let key = (if public {slot} else {0}, labels);
            *owners.entry(key.clone()).or_insert(0u64) |= index;
            outputs.push(key);
        }
        probes.push(outputs);
    }
    if args.next().is_some() {return None}
    Some(probes.iter().map(|row|row.iter().map(|key|owners[key].to_string())
              .collect::<Vec<_>>().join(",")).collect::<Vec<_>>().join(" "))
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let x=line?;
        match inspect(&x) {
            Some(s)=>println!("{s}"),
            None=>println!("invalid"),
        }
    }
    Ok(())
}

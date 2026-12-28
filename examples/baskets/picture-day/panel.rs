//! Count-only reconciliation for Picture Day, with no external dependencies.
//! One ASCII request per line: audit 76,72,44 55,63,45,29
use std::io::{self, BufRead};

fn row(s: &str) -> Option<Vec<u64>> {
    if s.is_empty() { return None; }
    s.split(',').map(|v| {
        if v.len() > 7 || v.len()>1 && v.starts_with('0') || !v.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        v.parse::<u64>().ok().filter(|&n| n<=1_000_000)
    }).collect()
}

fn show(v: &[u64]) -> String {
    v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

fn audit(a: &[u64], b: &[u64]) -> String {
    let mass = a.iter().sum::<u64>();
    let new = b.iter().sum::<u64>();
    if mass != new { return format!("total {mass} {new}"); }
    // The previous yes count consumes the first part of the current new bin.
    // This version never subtracts a larger number from a smaller one.
    let mut carry = 0;
    let mut quiet = Vec::new();
    let mut said = Vec::new();
    let mut drop = Vec::new();
    let size = a.len() as u64;
    for (i, &count) in a.iter().enumerate() {
        if b[i] < carry { return format!("below {i} {}",carry-b[i]); }
        let silent = b[i]-carry;
        if silent > count { return format!("above {i} {}",silent-count); }
        carry = count-silent;
        quiet.push(silent);
        said.push(carry);
        let j = i as u64;
        drop.push((size-j)*b[i]+(j+1)*b[i+1]);
    }
    assert_eq!(carry, b[a.len()]);
    let equal = drop.iter().zip(a).all(|(r,x)| *r==size*x);
    let span = if a.len()==3 {
        let low = said[0]+quiet[2];
        format!("{},{}",low,low+a[1])
    } else { "-".to_owned() };
    format!("fits {} {} {} {} {span}",show(&quiet),show(&said),show(&drop),if equal {"same"} else {"different"})
}

fn answer(line: &str) -> Option<String> {
    if line.len()>2048 || !line.bytes().all(|b| (32..=126).contains(&b)) { return None; }
    let mut fields=line.split_whitespace();
    if fields.next() != Some("audit") { return None; }
    let a=row(fields.next()?)?;
    let b=row(fields.next()?)?;
    if fields.next().is_some() || a.len()>65 || b.len()!=a.len()+1 { return None; }
    Some(audit(&a,&b))
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().split(b'\n') {
        let line=line?;
        let trimmed=line.strip_suffix(b"\r").unwrap_or(&line);
        let s=std::str::from_utf8(trimmed).ok().and_then(answer);
        println!("{}",s.as_deref().unwrap_or("invalid"));
    }
    Ok(())
}

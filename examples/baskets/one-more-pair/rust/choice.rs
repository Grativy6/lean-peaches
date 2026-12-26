//! Read n supplier_mask buyer_mask. Write public wire, verdict, and a private
//! alternative witness for the exercise. Only the wire belongs in the public log.
use std::io::{self, BufRead};

fn exchange(n: u32, a: u32, b: u32) -> (String, bool) {
    let reference = 1 << (n-1);
    let high = a & reference != 0;
    let mut wire = String::new();
    for i in (0..n-1).rev() {
        let differs = (a >> i & 1 != 0) != high;
        wire.push(if differs { '1' } else { '0' });
    }
    if !wire.contains('1') {
        wire.push(if b==0 { '1' } else { '0' });
        if b==0 { return (wire,true); }
        wire.push(if high { '0' } else { '1' });
        return (wire,!high);
    }
    wire.push(if high { '1' } else { '0' });
    // Buyer only gets the prefix and reference flag.
    let turn = wire.ends_with('1');
    let mut known = if turn { reference } else { 0 };
    for (i,digit) in wire.as_bytes()[..n as usize-1].iter().rev().enumerate() {
        if (*digit==b'1') != turn { known |= 1<<i; }
    }
    let ok = known & b == 0;
    wire.push(if ok { '1' } else { '0' });
    (wire,ok)
}

fn alternate(n: u32, a: u32, b: u32) -> Option<(u32,u32)> {
    let mask = (1<<n)-1;
    match (a,b) {
        (0,0) => Some((mask,0)),
        (x,0) if x==mask => Some((0,0)),
        (0,_) if n==1 => None,
        (0,_) => Some((0,if b==1 {2} else {1})),
        (x,_) => Some((x,b ^ (1 << (mask ^ x).trailing_zeros()))),
    }
}

fn request(line: &str) -> Option<String> {
    let mut items=line.split_whitespace();
    let n:u32=items.next()?.parse().ok()?;
    let a:u32=items.next()?.parse().ok()?;
    let b:u32=items.next()?.parse().ok()?;
    if items.next().is_some() || !(1..=17).contains(&n) || (a|b) >= (1<<n) { return None; }
    let (trace,ok)=exchange(n,a,b);
    if !ok { return Some(format!("{trace} review")); }
    if let Some((c,d))=alternate(n,a,b) {
        assert!((c,d)!=(a,b) && exchange(n,c,d)==(trace.clone(),true));
        Some(format!("{trace} clear {c} {d}"))
    } else { Some(format!("{trace} clear alone")) }
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!("{}",request(&line?).unwrap_or_else(||"invalid".to_owned()));
    }
    Ok(())
}

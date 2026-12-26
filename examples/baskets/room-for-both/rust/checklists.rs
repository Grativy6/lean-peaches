//! Deterministic transcript simulator. No network, files or external service.
//! Each line contains n, supplier mask, buyer mask, then the length of the
//! supplier's opening block in the switched plan. High numbered terms go first.
use std::io::{self, BufRead};

fn emit(word: u32, i: u32) -> char {
    if word & (1 << i) == 0 { '0' } else { '1' }
}

// At a leaf, the answering side only uses their own list and the public bits.
fn answer(own: u32, received: &str) -> char {
    if received.bytes().rev().enumerate().any(|(i, bit)| bit == b'1' && own & (1 << i) != 0) {
        '0'
    } else {
        '1'
    }
}

fn transcript(n: u32, supplier: u32, buyer: u32, prefix: u32) -> (String, String, char) {
    let bits: String = (0..n).rev().map(|i| emit(supplier,i)).collect();
    let flag = if supplier & buyer == 0 { '1' } else { '0' };
    let mut direct = bits.clone();
    direct.push(answer(buyer, &bits));
    let mut split = bits[..prefix as usize].to_owned();
    if split.contains('1') {
        // All remaining supplier flags, then the buyer's verdict.
        split.push_str(&bits[prefix as usize..]);
        let reply = answer(buyer, &split);
        split.push(reply);
    } else {
        // The prefix is known clear. The buyer sends only the remaining flags.
        for i in (0..n-prefix).rev() { split.push(emit(buyer,i)); }
        let reply = answer(supplier, &split);
        split.push(reply);
    }
    (direct,split,flag)
}

fn request(line: &str) -> Option<String> {
    let mut it=line.split_ascii_whitespace();
    let n:u32=it.next()?.parse().ok()?;
    let a:u32=it.next()?.parse().ok()?;
    let b:u32=it.next()?.parse().ok()?;
    let k:u32=it.next()?.parse().ok()?;
    if it.next().is_some() || n>17 || (a | b) >= (1 << n) || k>n {return None;}
    let (direct,split,flag)=transcript(n,a,b,k);
    Some(format!("{direct} {split} {flag}"))
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!("{}",request(&line?).unwrap_or_else(|| "invalid".to_owned()));
    }
    Ok(())
}

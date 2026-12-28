//! Two lists of positive frequencies. One reply per input line.
//! No sorting or number supplied by the sender is trusted.
use std::collections::BTreeMap;
use std::io::{self, BufRead};
use std::fmt::Display;

type Count = u128;
type Bag = BTreeMap<Count, usize>;
type Answer<T> = Result<T, &'static str>;
const ENTRIES: usize = 191;
const MAX: Count = 1 << 108;

fn row(text: &str) -> Answer<Vec<Count>> {
    if text == "-" { return Ok(Vec::new()); }
    let mut v = Vec::new();
    for s in text.split(',') {
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) || s.starts_with('0') {
            return Err("syntax");
        }
        let x = s.parse::<Count>().map_err(|_| "outside")?;
        if x > MAX || v.len() == ENTRIES { return Err("outside"); }
        v.push(x);
    }
    Ok(v)
}

fn list<T: Display>(v: &[T]) -> String {
    if v.is_empty() { return "-".into(); }
    v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

fn strip(odd: bool, m: Count, a: Count) -> Vec<Count> {
    if odd {
        (1..=a).map(|j| m*j*(a+1-j)).collect()
    } else {
        (1..a).flat_map(|j| [j*(m/a); 2]).collect()
    }
}

fn encode(shape: &[Count]) -> Answer<(Count, Vec<Count>, Vec<Count>)> {
    let mut total = 0;
    let mut m = 1;
    let mut odds = 0;
    for &n in shape {
        if n < 2 { return Err("shape"); }
        total += if n%2 == 0 { n } else { n/2+1 };
        if total > ENTRIES as Count { return Err("outside"); }
        if n%2 == 0 { m *= n/2+1; } else { odds += 1; }
    }
    if odds < 3 || odds%2 == 0 { return Err("shape"); }
    let (mut u, mut v) = (Vec::new(), Vec::new());
    for &n in shape {
        let odd = n%2 != 0;
        let side = if odd { &mut v } else { &mut u };
        side.extend(strip(odd,m,n/2+1));
    }
    u.sort_unstable();
    v.sort_unstable();
    Ok((m,u,v))
}

fn peel(values: &[Count], odd: bool, m: Count, out: &mut Vec<Count>) -> Answer<()> {
    let mut bag: Bag = Bag::new();
    for &x in values { *bag.entry(x).or_default() += 1; }
    let mut left = values.len();
    while let Some((&x,_)) = bag.first_key_value() {
        let (p,q) = if odd { (x,m) } else { (m,x) };
        if p%q != 0 { return Err("refuse ratio"); }
        let a = p/q;
        if !(2..=left as Count).contains(&a) { return Err("refuse width"); }
        let block = strip(odd,m,a);
        for k in block {
            let n = bag.get_mut(&k).ok_or("refuse multiplicity")?;
            *n -= 1;
            if *n == 0 { bag.remove(&k); }
            left -= 1;
        }
        out.push(2*(a-1)+Count::from(odd));
    }
    Ok(())
}

fn decode(mut u: Vec<Count>, mut v: Vec<Count>) -> Answer<String> {
    if u.len()+v.len() > ENTRIES { return Err("outside"); }
    u.sort_unstable();
    v.sort_unstable();
    let m = if u.is_empty() { 1 } else { u[0]+u[u.len()-1] };
    let mut shape = Vec::new();
    peel(&u,false,m,&mut shape)?;
    peel(&v,true,m,&mut shape)?;
    shape.sort_unstable();
    let (scale,a,b) = encode(&shape).map_err(|_| "refuse parity")?;
    if scale != m { return Err("refuse scale"); }
    if (u,v) != (a,b) { return Err("refuse roundtrip"); }
    let n = shape.iter().sum::<Count>();
    Ok(format!("manual {} {} {} {}", m,n,n/2,list(&shape)))
}

fn run(line: &str) -> Answer<String> {
    if line.len()>7000 || !line.is_ascii() { return Err("syntax"); }
    match line.split(' ').collect::<Vec<_>>().as_slice() {
        ["make", ns] => {
            let (_,u,v) = encode(&row(ns)?)?;
            Ok(format!("read {} {}",list(&u),list(&v)))
        }
        ["read", a,b] => decode(row(a)?,row(b)?),
        _ => Err("syntax")
    }
}

fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut line = Vec::with_capacity(7000);
    loop {
        line.clear();
        let (mut got,mut overflow) = (false,false);
        loop {
            let buf = input.fill_buf()?;
            if buf.is_empty() { break; }
            got = true;
            let end = buf.iter().position(|b| *b == b'\n');
            let n = end.unwrap_or(buf.len());
            if line.len()+n > 7001 { overflow=true; }
            if !overflow { line.extend_from_slice(&buf[..n]); }
            input.consume(n+usize::from(end.is_some()));
            if end.is_some() { break; }
        }
        if !got { break; }
        if line.last()==Some(&b'\r') { line.pop(); }
        let input = std::str::from_utf8(&line).ok().filter(|_| !overflow);
        match input.ok_or("syntax").and_then(run) {
            Ok(answer) => println!("{answer}"),
            Err(reason) => println!("{reason}"),
        }
    }
    Ok(())
}

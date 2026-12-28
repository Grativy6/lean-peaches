//! Quote one part per drawer from the second envelope alone.
//! A gap estimate is only used after reproducing the complete packet.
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

fn stock(text: &str) -> Answer<Count> {
    if text.is_empty() || (text.len()>1 && text.starts_with('0')) ||
       !text.bytes().all(|b| b.is_ascii_digit()) {return Err("syntax");}
    text.parse::<Count>().map_err(|_| "outside")
}

fn gcd(mut a: Count,mut b: Count) -> Count {
    while b!=0 { (a,b)=(b,a%b); }
    a
}

fn impressions(bag: &Bag,x: Count) -> usize {
    bag.get(&x).copied().unwrap_or(0)
}

fn read(input: &[Count],stock: Count) -> Answer<String> {
    let mut bag=Bag::new();
    let mut grid=0;
    for &x in input {
        *bag.entry(x).or_default()+=1;
        grid=gcd(grid,x);
    }
    let mut peaks=bag.keys().rev();
    let h=*peaks.next().ok_or("refuse empty")?;
    let j=peaks.next().copied().unwrap_or(0);
    let top=impressions(&bag,h);
    let second=impressions(&bag,j);
    let gap=h-j;
    let split=h<=3*gap || top==second;
    let halve=h==grid || top==impressions(&bag,h-grid);
    if (split && gap%2!=0)||(halve && grid%2!=0) {return Err("refuse half");}
    let m=if split {gap/2} else {gap};
    let backup=if halve {grid/2} else {grid};
    if m==0 || backup!=m {return Err("refuse readings");}
    let mut remaining=input.len();
    let mut odd=Vec::new();
    while let Some((&x,_))=bag.first_key_value(){
        if x%m!=0 { return Err("refuse ratio"); }
        let a=x/m;
        if a<2 || a>remaining as Count {return Err("refuse width");}
        for i in 1..=a {
            let v=m*i*(a+1-i);
            let n=bag.get_mut(&v).ok_or("refuse copies")?;
            *n-=1;
            if *n==0 {bag.remove(&v);}
            remaining-=1;
        }
        odd.push(2*a-1);
    }
    if odd.len()<3 || odd.len()%2!=1 {return Err("refuse number");}
    let cap=odd.iter().sum::<Count>()+2*(m-1);
    let action=if stock>=cap {"enough"} else {"short"};
    Ok(format!("fit {h} {j} {top} {second} {grid} {m} {cap} {action} {}",list(&odd)))
}

fn issue(m: Count,odd: Vec<Count>) -> Answer<String> {
    if m==0 || odd.len()<3 || odd.len()%2==0 || odd.iter().any(|x| *x<3 || *x%2==0){
        return Err("shape");
    }
    if m>MAX {return Err("outside");}
    let mut v=Vec::new();
    for n in odd {
        let a=n/2+1;
        if a>ENTRIES as Count-v.len() as Count {return Err("outside");}
        for j in 1..=a {
            let x=m*j*(a+1-j);
            if x>MAX {return Err("outside");}
            v.push(x);
        }
    }
    v.sort_unstable();
    Ok(list(&v))
}

fn run(line: &str) -> Answer<String> {
    if line.len()>7000 || !line.is_ascii() { return Err("syntax"); }
    match line.split(' ').collect::<Vec<_>>().as_slice() {
        ["quote", n, b] => read(&row(b)?,stock(n)?),
        ["make",m,ns] => issue(stock(m)?,row(ns)?),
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

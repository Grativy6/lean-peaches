//! A missing bit on a two-height report. No floating point or unbounded search.
//! All incoming numbers are decimal u64. Wider scratch space covers the estimates.
use std::io::{self,BufRead};
type N = u128;
type Answer<T> = Result<T,&'static str>;

fn number(t:&str) -> Answer<N> {
    if t.is_empty() || t.len()>1 && t.starts_with('0') ||
        !t.bytes().all(|b| b.is_ascii_digit()) { return Err("syntax"); }
    t.parse::<u64>().map(N::from).map_err(|_| "outside")
}

fn root(target:N,p:N) -> N {
    // Locate the last z with z(z+p) <= target. Here p is zero or one.
    let (mut lo,mut hi)=(0,1u128<<32);
    while hi-lo>1 {
        let z=lo+(hi-lo)/2;
        if z*(z+p)<=target {lo=z} else {hi=z}
    }
    lo
}

struct Menu { gap:N, c:N, d:N, full:N, half:N }

fn menu(h:N,j:N) -> Menu {
    if h<=j {return Menu{gap:0,c:0,d:0,full:0,half:0};}
    let gap=h-j;
    let c=root(h/gap,0);
    let d=if gap%2==0 {root(h/(gap/2),1)} else {0};
    let full=if c>=2 && gap*c*c==h {gap} else {0};
    let half=if gap%2==0 && (j==0 || (d>=2 && (gap/2)*d*(d+1)==h)) {gap/2} else {0};
    Menu{gap,c,d,full,half}
}

fn read(h:N,j:N,extra:Option<&str>) -> Answer<String> {
    let Menu{gap,c,d,full,half}=menu(h,j);
    let state=match (full!=0,half!=0) {
        (false,false)=>"none",
        (true,true)=>"ask",
        _=>"one"
    };
    if let Some(bit)=extra {
        if state!="ask" {return Err("no-question");}
        let scale=match bit {"yes"=>half,"no"=>full,_=>return Err("syntax")};
        return Ok(format!("scale {scale}"))
    }
    Ok(format!("{state} {gap} {c} {d} {full} {half}"))
}

fn lengths(ns:&[N]) -> String {
    ns.iter().map(N::to_string).collect::<Vec<_>>().join(",")
}

fn make(c:N,d:N) -> Answer<String> {
    if c>u32::MAX as N || d>u32::MAX as N {return Err("outside");}
    if c<2 || d<2 || 2*c*c!=d*(d+1) {return Err("miss");}
    // LowEdge and Edge use different pairs. Each row lists physical lengths.
    let f=d-c+2;
    let q=2*c-d;
    let lime=lengths(&[2,4*c-3,2*f-1,2*f-1]);
    let plum=lengths(&[4*d-1,3,3]);
    let river=lengths(&[2,2,2,3,4*c-3,4*c-3]);
    let hill=lengths(&[6,2*q-1,2*q-1,4*d-1]);
    let low=4*d+5;
    let edge=8*c+3;
    Ok(format!("pair {low} {edge} {lime} {plum} {river} {hill}"))
}

fn run(line:&str) -> Answer<String> {
    if line.len()>96 || !line.is_ascii() {return Err("syntax");}
    match line.split(' ').collect::<Vec<_>>().as_slice() {
        ["read",h,j]=>read(number(h)?,number(j)?,None),
        ["answer",h,j,bit]=>read(number(h)?,number(j)?,Some(bit)),
        ["make",c,d]=>make(number(c)?,number(d)?),
        _=>Err("syntax")
    }
}

fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut line = Vec::with_capacity(96);
    loop {
        line.clear();
        let (mut got,mut overflow) = (false,false);
        loop {
            let buf = input.fill_buf()?;
            if buf.is_empty() { break; }
            got = true;
            let end = buf.iter().position(|b| *b == b'\n');
            let n = end.unwrap_or(buf.len());
            if line.len()+n > 97 { overflow=true; }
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

//! Inspect one declared run and a finite menu of alternatives. Return a
//! concrete witness per hidden date, preserving the original menu slot.
//! A bit of 1 means clockwise. Compare unordered labels, never raw directions.
use std::io::{self,BufRead};

fn number(s:&str)->Option<usize>{
    if s.is_empty() || s.starts_with('0') || s.len()>2 || !s.bytes().all(|c|c.is_ascii_digit()) {
        return None
    }
    s.parse().ok()
}
fn record(n:usize,s:&str)->Option<(usize,Vec<u64>)>{
    let (id,bits)=s.split_once(':')?;
    let i=number(id)?-1;
    if i>=n || !(2..=128).contains(&bits.len()) {return None}
    let mut labels=Vec::new();
    for b in bits.bytes(){
        let j=match b {b'1'=>(i+1)%n,b'0'=>(i+n-1)%n,_=>return None};
        labels.push((1u64<<i)|(1u64<<j));
    }
    Some((i,labels))
}

fn inspect(line:&str)->Option<String>{
    let mut words=line.split_ascii_whitespace();
    let n=number(words.next()?)?;
    if !(3..=64).contains(&n){return None}
    let (i,reference)=record(n,words.next()?)?;
    let mut full=None;
    let mut panel=vec![0;reference.len()];
    for (k,s) in words.enumerate(){
        if k>=4096 {return None}
        let (j,labels)=record(n,s)?;
        if labels.len()!=reference.len(){return None}
        if i==j{continue}
        let mut diff=labels.iter().zip(&reference).enumerate()
            .filter_map(|(p,(u,v))| if u!=v {Some(p)} else {None});
        match (diff.next(),diff.next()){
            (None,_)=>{full.get_or_insert(k+1);},
            (Some(t),None) if panel[t]==0 => panel[t]=k+1,
            _=>()
        }
    }
    if let Some(k)=full{return Some(format!("full {k}"))}
    let kind=if panel.contains(&0){"gap"}else{"trap"};
    Some(format!("{kind} {}", panel.iter().map(usize::to_string).collect::<Vec<_>>().join(" ")))
}

fn main()->io::Result<()>{
    for raw in io::stdin().lock().lines(){
        println!("{}",inspect(&raw?).unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}

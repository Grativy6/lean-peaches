//! Read one or two partial policies. No state or network. Numeric ceilings only.
//! Single: hold n visible p q [mask=grant ...]
//! Pair: pair n visible p q [mask=grant ...] | [mask=grant ...]
#![forbid(unsafe_code)]
use std::io::{self,BufRead};
type Row=(u32,u32);

fn number(s:&str)->Option<u32>{
    if s.is_empty() || !s.bytes().all(|v|v.is_ascii_digit()) || (s.len()>1 && s.starts_with('0')) {return None}
    s.parse().ok()
}
fn ledger(ws:&[&str],limit:u32)->Option<Vec<Row>>{
    if ws.len()>256{return None}
    ws.iter().map(|s|{
        let (x,u)=s.split_once('=')?;
        let mask=number(x)?;
        let val=number(u)?;
        if mask>=limit || val>17{return None}
        Some((mask,val))
    }).collect()
}
fn gap(x:u32,y:u32)->u32{(x&!y).count_ones()}
fn distance(l:&[Row],m:&[Row])->u32{
    l.iter().flat_map(|&(x,u)|m.iter().map(move|&(y,v)|u.saturating_sub(v+gap(x,y)))).max().unwrap_or(0)
}
fn valid(l:&[Row])->bool{
    l.iter().all(|&(x,v)|v<=x.count_ones()) && distance(l,l)==0
}
fn ends(l:&[Row],s:u32)->Row{
    let mut low=0;
    let mut high=s.count_ones();
    for &(x,v) in l {
        low=low.max(v.saturating_sub(gap(x,s)));
        high=high.min(v+gap(s,x));
    }
    assert!(low<=high);(low,high)
}
fn run(text:&str)->Option<String>{
    let mut words=text.split_ascii_whitespace();
    let mode=words.next()?;
    let n=number(words.next()?)?;
    let s=number(words.next()?)?;
    let p=number(words.next()?)?;
    let q=number(words.next()?)?;
    if n>17 || s>=1<<n || p>17 || q>17{return None}
    let tail:Vec<_>=words.collect();
    let cap=s.count_ones();
    match mode {
        "hold" => {
            let l=ledger(&tail,1<<n)?;
            if !valid(&l){return Some("inconsistent".into())}
            let (x,y)=ends(&l,s);
            let a=y.min(x+p);
            let b=(cap-a).min(cap-y+q);
            let gap=y-x;
            let peak=y+cap-x;
            let held=cap-a-b;
            assert_eq!(held,gap.saturating_sub(p+q));
            Some(format!("ok {x} {y} {gap} {peak} {a} {b} {held}"))
        },
        "pair" => {
            let cut=tail.iter().position(|v|*v=="|")?;
            let l=ledger(&tail[..cut],1<<n)?;
            let m=ledger(&tail[cut+1..],1<<n)?;
            if !valid(&l)||!valid(&m){return Some("inconsistent".into())}
            let (x,y)=ends(&l,s);
            let (u,v)=ends(&m,s);
            let high=y.saturating_sub(u);
            let reverse=v.saturating_sub(x);
            let left=distance(&l,&m);
            let right=distance(&m,&l);
            let a=x.max(y.min(u));
            let c=u.max(v.min(x));
            let fits=u32::from(left<=p && right<=q);
            Some(format!("pair {x} {y} {u} {v} {high} {reverse} {left} {right} {a} {c} {fits}"))
        },
        _=>None
    }
}
fn main()->io::Result<()>{
    for line in io::stdin().lock().lines(){
        println!("{}",run(&line?).unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}

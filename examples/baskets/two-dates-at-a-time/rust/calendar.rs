//! Determine the reach of a schedule, never mark the unseen policy as passed.
//! Input "5 1-2 4-5 2-3" describes five dates with three comparisons.
//! Keep a spanning forest, propose links, or show a cut that no check crosses.
use std::io::{self,BufRead};

fn number(x:&str)->Option<usize>{
    if x.is_empty() || x.len()>2 || x.starts_with('0') ||
        !x.bytes().all(|c|c.is_ascii_digit()) {return None}
    x.parse().ok()
}
fn show(xs:Vec<String>)->String{
    if xs.is_empty() {"-".into()} else {xs.join(",")}
}
fn review(line:&str)->Option<String>{
    let mut args=line.split_ascii_whitespace();
    let t=number(args.next()?)?;
    if !(2..=64).contains(&t) {return None}
    let mut group:Vec<_>=(1..=t).collect();
    let mut keep=vec![];
    for (k,pair) in args.enumerate(){
        if k>=4096 {return None}
        let (a,b)=pair.split_once('-')?;
        let (a,b)=(number(a)?,number(b)?);
        if a>t || b>t {return None}
        let (u,v)=(group[a-1],group[b-1]);
        if u!=v {
            let low=u.min(v);
            let high=u.max(v);
            for i in &mut group { if *i==high {*i=low} }
            keep.push((k+1).to_string());
        }
    }
    let extras:Vec<_>=group.iter().enumerate().skip(1)
        .filter(|(k,i)|k+1==**i).map(|(_,i)|format!("1-{i}")).collect();
    let status=if extras.is_empty() {"linked"} else {"split"};
    let word:String=group.iter().map(|&i|if i==1 {'0'} else {'1'}).collect();
    Some(format!("{status} {word} {} {}",show(keep),show(extras)))
}

fn main()->io::Result<()>{
    for raw in io::stdin().lock().lines(){
        println!("{}",review(&raw?).unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}

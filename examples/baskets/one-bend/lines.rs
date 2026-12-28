//! Count how many distinct observations can be explained by one or two
//! unrestricted lines. The independent segment test in check.py handles the join.
//! Usage: one row per gap on stdin, with integer x,y in the printed grid.
use std::collections::BTreeSet;
use std::io::{self, Read};
type Point=(i64,i64);

fn collect(pts:&[Point], w:i64) -> BTreeSet<u64> {
    let mut norms=vec![(1,0),(0,1)];
    for (j,&(x,y)) in pts.iter().enumerate() {
        for &(u,v) in &pts[..j] { norms.push((v-y,x-u)); }
    }
    let mut masks=BTreeSet::new();
    masks.insert(0);
    for (u,v) in norms {
        let mut a:Vec<_>=pts.iter().enumerate().map(|(i,&(x,y))|(u*x+v*y,i)).collect();
        a.sort_unstable();
        let width=w*(u.abs()+v.abs());
        let mut last=0;
        let mut set=0u64;
        for first in 0..a.len() {
            while last<a.len() && a[last].0-a[first].0<=width {
                set |= 1u64<<a[last].1;
                last+=1;
            }
            // A tied group must be taken together when the window starts here.
            if first==0 || a[first].0!=a[first-1].0 { masks.insert(set); }
            set &= !(1u64<<a[first].1);
        }
    }
    masks
}

fn summary(pts:&[Point], w:i64) -> (u32,usize,u64,u32) {
    let all=collect(pts,w);
    let best=all.iter().map(|m|m.count_ones()).max().unwrap_or(0);
    let mut common=!0u64;
    let mut count=0;
    let mut two=0;
    for &a in &all {
        if a.count_ones()==best { common&=a;count+=1; }
        for &b in &all {
            if b>a { break; }
            two=two.max((a|b).count_ones());
        }
    }
    (best,count,common,two)
}
fn read(text:&str)->Result<Vec<Point>,&'static str>{
    let mut pts=Vec::new();
    for line in text.lines(){
        if pts.len()>=63 {return Err("too many");}
        let (x,y)=line.split_once(',').ok_or("need two coordinates")?;
        let num=|s:&str|s.parse::<i64>().ok().filter(|x|(-10000..=10000).contains(x)).ok_or("range");
        let p=(num(x)?,num(y)?);
        if pts.contains(&p){return Err("duplicate")}
        pts.push(p)
    }
    Ok(pts)
}
fn main(){
    let mut text=String::new();
    if io::stdin().take(2049).read_to_string(&mut text).is_err() || text.len()>2048{
        eprintln!("invalid input");std::process::exit(2)
    }
    let pts=read(&text).unwrap_or_else(|e|{eprintln!("{e}");std::process::exit(2)});
    for w in 0..=1 {
        let (a,n,common,b)=summary(&pts,w);
        println!("{w} {a} {n} {common} {b}");
    }
}

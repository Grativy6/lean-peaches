//! Compare two reviews of the same labeled rivals under the broad-first-position convention.
//! The broad offer is present at input position 1. Its turn can be anywhere in the order.
use std::io::{self, BufRead};

fn number(s: &str) -> Option<usize> {
    let x: usize = s.parse().ok()?;
    (x.to_string()==s).then_some(x)
}
fn word(t:usize, s:&str) -> Option<usize> {
    if t==0 { return (s=="-").then_some(0); }
    if s.len()!=t { return None; }
    s.bytes().enumerate().try_fold(0, |a,(j,c)| match c {
        b'0'=>Some(a), b'1'=>Some(a | 1<<j), _=>None
    })
}
fn order(m:usize,s:&str) -> Option<usize> {
    let mut seen=0;
    let mut early=None;
    for part in s.split(',') {
        let j=number(part)?.checked_sub(1)?;
        if j>m || seen & (1<<j)!=0 { return None; }
        if j==0 { early=Some(seen>>1); }
        seen|=1<<j;
    }
    if seen!=(1<<(m+1))-1 { return None; }
    early
}
fn ids(v:&[usize]) -> String {
    v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}
fn witness(m:usize,mask:usize) -> String {
    let mut slots:Vec<_>=(0..m).filter(|j| mask&(1<<j)!=0).map(|j|j+2).collect();
    slots.push(1);
    slots.extend((0..m).filter(|j| mask&(1<<j)==0).map(|j|j+2));
    ids(&slots)
}
const NONE:usize=usize::MAX;
struct Policy {
    // For each full item selection, the mask of competitors.
    rivals:Vec<usize>,
    // For each early set, the first selection with no remaining competitor.
    first:Vec<usize>,
}
impl Policy {
    fn new(t:usize,k:usize,raw:&[usize]) -> Self {
        let m=raw.len();
        let mut rivals=vec![];
        let mut first=vec![NONE;1<<m];
        for selection in 0usize..(1<<t) {
            if selection.count_ones() as usize != k.min(t) { continue; }
            let mask=raw.iter().enumerate().fold(0,|a,(j,row)|
                if row&selection==0 { a | 1<<j } else { a });
            first[mask]=first[mask].min(rivals.len());
            rivals.push(mask);
        }
        for bit in 0..m {
            for s in 0..first.len() {
                if s&(1<<bit)!=0 { first[s]=first[s].min(first[s^(1<<bit)]); }
            }
        }
        Self{rivals,first}
    }
    fn id(&self,s:usize) -> usize {
        if self.first[s]==NONE { 0 } else { self.first[s]+1 }
    }
    fn covers(&self, next:&Self,m:usize) -> String {
        let mut map=vec![];
        for (i,&r) in self.rivals.iter().enumerate() {
            let code=next.id(r);
            if code==0 { return format!("switch {} {} {}",i+1,r,witness(m,r)); }
            map.push(code);
        }
        format!("keeps {}",ids(&map))
    }
}
fn show(q:&[u64;4])->String {
    format!("{},{},{},{}",q[0],q[1],q[2],q[3])
}
fn compare(a:&Policy,b:&Policy,m:usize)->String {
    let mut facts=vec![1u64;m+1];
    for i in 1..=m { facts[i]=(i as u64)*facts[i-1]; }
    let mut rows=vec![[0u64;4];m+1];
    let mut sum=[0u64;4];
    for s in 0usize..(1<<m) {
        let k=s.count_ones() as usize;
        let idx=(a.first[s]!=NONE) as usize + 2*((b.first[s]!=NONE) as usize);
        let cost=facts[k]*facts[m-k];
        rows[k][idx]+=cost;
        sum[idx]+=cost;
    }
    let by_slot=rows.iter().map(show).collect::<Vec<_>>().join(" ");
    format!("{} | {} | {} | {}",show(&sum),by_slot,a.covers(b,m),b.covers(a,m))
}
fn process(s:&str)->Option<String> {
    if !s.is_ascii() || s.len()>4096 { return None; }
    let mut part=s.split_ascii_whitespace();
    let mode=part.next()?;
    let t=number(part.next()?)?;
    let k=number(part.next()?)?;
    let h=number(part.next()?)?;
    let l=number(part.next()?)?;
    let m=number(part.next()?)?;
    if [t,k,h,l,m].into_iter().any(|n|n>17) { return None; }
    let x=(0..m).map(|_|word(t,part.next()?)).collect::<Option<Vec<_>>>()?;
    let y=(0..m).map(|_|word(h,part.next()?)).collect::<Option<Vec<_>>>()?;
    let early=match mode { "compare"=>None, "order"=>Some(order(m,part.next()?)?), _=>return None };
    if part.next().is_some(){ return None; }
    let a=Policy::new(t,k,&x);
    let b=Policy::new(h,l,&y);
    Some(match early {
        Some(mask)=>format!("set {mask} blue {} gold {}",a.id(mask),b.id(mask)),
        None=>compare(&a,&b,m)
    })
}
fn main(){
    for record in io::stdin().lock().lines(){
        let Ok(s)=record else { break; };
        println!("{}",process(&s).as_deref().unwrap_or("invalid"));
    }
}

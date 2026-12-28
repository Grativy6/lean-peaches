//! B68. Price a reporting alphabet from a supplied table of at most ten histories.
//! A dot denotes an impossible assignment, not a claim about which program ran.
use std::io::{self,BufRead};

fn color(g:&[u16;10],order:&[usize],i:usize,used:usize,colors:&mut [u16;10],best:&mut usize) {
    if used>=*best {return}
    if i==order.len(){*best=used;return}
    let v=order[i];
    for c in 0..=used {
        if colors[c]&g[v]==0 {
            colors[c]|=1<<v;
            color(g,order,i+1,used.max(c+1),colors,best);
            colors[c]^=1<<v;
        }
    }
}
fn evaluate(s:&str)->String {
    let parts=s.split(' ').collect::<Vec<_>>();
    let [r,w,t]=parts.as_slice()else{return "invalid".into()};
    let n=r.len();
    if !(1..=10).contains(&n)||parts.iter().any(|p|p.len()!=n||!p.bytes().all(|x|x.is_ascii_digit())){
        return "invalid".into()
    }
    let mut groups=[0u16;10];
    let mut edges=[0u16;10];
    let mut vertices=0u16;
    let at=|p:&str,i:usize|usize::from(p.as_bytes()[i]-b'0');
    for i in 0..n {
        let a=at(w,i);
        groups[at(r,i)]|=1<<at(t,i);
        vertices|=1<<a;
        for j in 0..i {
            if at(r,i)==at(r,j)&&at(t,i)!=at(t,j){
                let b=at(w,j);
                if a==b{return ". .".into()}
                edges[a]|=1<<b;
                edges[b]|=1<<a;
            }
        }
    }
    let yes=groups.iter().map(|p|p.count_ones()).max().unwrap();
    let mut order:Vec<_>=(0..10).filter(|&x|vertices&(1<<x)!=0).collect();
    order.sort_by_key(|&j|std::cmp::Reverse(edges[j].count_ones()));
    let mut best=order.len();
    color(&edges,&order,0,0,&mut [0u16;10],&mut best);
    format!("{yes} {best}")
}
fn main()->io::Result<()>{
    for s in io::stdin().lock().lines(){println!("{}",evaluate(&s?));}
    Ok(())
}

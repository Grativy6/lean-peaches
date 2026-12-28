// Independent calculation from endpoint cuts. All edge lengths are positive.
// On a shortest route the preceding vertex has a strictly smaller distance.
use std::io::{self,Write};
type Edge=(usize,usize,usize);
const NEVER:usize=10000;

fn distance(n:usize,used:&[Edge],mask:usize)->(Vec<usize>,usize,usize){
    let mut seen=vec![false;n+1];
    let mut dist=vec![NEVER;n+1];dist[0]=0;
    let mut ways=vec![0usize;n+1];ways[0]=1;
    let mut pick=vec![0usize;n+1];
    for _ in 0..=n{
        let a=(0..=n).filter(|&x|!seen[x]).min_by_key(|&x|dist[x]).unwrap();
        if dist[a]==NEVER{break;}
        seen[a]=true;
        for(j,&(x,y,price))in used.iter().enumerate(){
            if mask>>j&1==0||price==0{continue;}
            let b=if x==a{y}else if y==a{x}else{continue};
            let c=dist[a]+price;let row=pick[a]|(1<<j);
            if c<dist[b]{
                dist[b]=c;ways[b]=ways[a];pick[b]=row;
            }else if c==dist[b]{
                ways[b]+=ways[a];pick[b]=pick[b].min(row);
            }
        }
    }
    (dist,ways[n],pick[n])
}
fn portfolios(n:usize,scheme:usize,out:&mut impl Write)->io::Result<()>{
    let mut edge=vec![];
    for i in 0..n{for j in i+1..=n{
        let price=if scheme==0{1}else{1+(j-i).abs_diff(3).pow(2)};
        edge.push((i,j,price));
    }}
    for mask in 0usize..1<<edge.len(){
        let(mut levels,ways,pick)=distance(n,&edge,mask);
        let cost=if levels[n]==NEVER{-1}else{levels[n]as i32};
        writeln!(out,"0 {n} {scheme} {mask} 0 {cost} {ways} {pick}")?;
        writeln!(out,"1 {n} {scheme} {mask} 0 {cost} {cost}")?;
        let bound=levels[n];
        for z in &mut levels{*z=if bound==NEVER{usize::from(*z==NEVER)}else{(*z).min(bound)};}
        let mut base=0usize;
        for i in 0..n{if levels[i]>levels[i+1]{base|=1<<i;}}
        for h in 0..levels[n]{
            let mut rival=base;
            for i in 0..n{
                if (levels[i]>h)!=(levels[i+1]>h){rival^=1<<i;}
            }
            let mut answers=0usize;
            for (j,&(x,y,_)) in edge.iter().enumerate(){
                if mask>>j&1!=0&&(levels[x]>h)!=(levels[y]>h){answers|=1<<j;}
            }
            writeln!(out,"2 {n} {scheme} {mask} {h} {base} {rival} {answers}")?;
        }
    }
    Ok(())
}
fn split(low:usize,high:usize,questions:usize,depth:&mut [usize]){
    if low==high{depth[low]=questions;return;}
    let first=low+(high-low).div_ceil(2);
    split(low,first-1,questions+1,depth);
    split(first,high,questions+1,depth);
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for n in 0..=5{for scheme in 0..=1{portfolios(n,scheme,&mut out)?;}}
    for n in 1usize..=6{
        let d=n.ilog2()+1;
        writeln!(out,"3 {n} 0 0 0 {n} {d} {d}")?;
    }
    for x in 0..=10{for y in 0..=10{
        let a=[(0,3,1),(1,5,1),(1,3,x),(0,5,y)];
        let d=distance(5,&a,15).0[5];
        let cost=if d==NEVER{-1}else{d as i32};
        writeln!(out,"4 5 {x} {y} 0 {cost} {cost}")?;
    }}
    let mut binomial=vec![1usize];
    for n in 0..=17{
        let mut depth=vec![0;n+1];
        split(0,n,0,&mut depth);
        for k in 0..=n{
            writeln!(out,"5 {n} {k} 0 0 {} {} {}",binomial[k],k%2,depth[k])?;
        }
        binomial.push(0);
        for j in (1..=n+1).rev(){binomial[j]+=binomial[j-1];}
    }
    out.flush()
}

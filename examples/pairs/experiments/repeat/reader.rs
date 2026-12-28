//! Directly compare every unordered pair of the 20 raw votes at every position.
//! Delete from the position list first. Rebuild first and later appearances next.
use std::io::{self, Write};
fn disagree(v:&[u8])->usize{
    let mut s=0;
    for (i,a) in v.iter().enumerate(){
        for b in &v[..i]{if a!=b{s+=1}}
    }
    s
}
fn main(){
    let mut w=io::BufWriter::new(io::stdout().lock());
    let mut contexts:Vec<Vec<u8>>=Vec::new();
    let mut rows=Vec::new();
    for s in include_str!("votes.txt").lines(){
        let data:Vec<u8>=s.split_whitespace().map(|x|x.parse().unwrap()).collect();
        assert_eq!(data.len(),45);
        let x=data[..5].to_vec();
        let id=match contexts.iter().position(|c|*c==x){
            Some(i)=>i+1,None=>{contexts.push(x);contexts.len()}
        };
        rows.push((id,disagree(&data[5..25]),disagree(&data[25..45])))
    }
    assert_eq!(rows.len(),126);
    assert_eq!(contexts.len(),86);
    for mode in (0..=2).rev(){
        let bound=if mode==0 {0}else{86};
        for omit in (if mode==0{0}else{1}..=bound).rev(){
            let mut seen=[false;87];
            let mut totals=[0usize;4];
            let mut remove=false;
            let mut mul=0;
            let(mut x,mut y)=(0,0);
            for &(id,a,b) in &rows{
                if omit==id{
                    x=a;y=b;mul+=1;
                    if mode==2||!remove{remove=true;continue}
                }
                let at=usize::from(seen[id]);
                totals[at]+=a;
                totals[at+2]+=b;
                seen[id]=true
            }
            let [p,q,r,s]=totals;
            writeln!(w,"{mode} {omit} {mul} {x} {y} {p} {q} {r} {s}").unwrap()
        }
    }
}

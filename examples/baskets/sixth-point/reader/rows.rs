//! Rank of all six-point choices by fraction-free elimination with row swaps.
use std::io::{self,Read,Write};

fn rank(mut a:[[i128;6];6])->u8{
    let mut k=0;
    let mut prev=1;
    for col in 0..6{
        let Some(i)=(k..6).find(|&s|a[s][col]!=0) else{continue};
        a.swap(k,i);
        let v=a[k][col];
        for t in k+1..6{
            let x=a[t][col];
            for j in col+1..6{
                let z=v*a[t][j]-x*a[k][j];
                assert_eq!(z%prev,0);
                a[t][j]=z/prev
            }
            a[t][col]=0
        }
        prev=v;
        k+=1
    }
    k as u8
}

fn stencil(data:&str)->Result<Vec<u8>,&'static str>{
    let raw:Vec<i128>=data.split_ascii_whitespace().map(|s|s.parse::<i128>())
        .collect::<Result<_,_>>().map_err(|_|"integer")?;
    if raw.len()!=13||raw.iter().any(|q|!(-32..=32).contains(q))||raw[0]<=0{return Err("dimensions")}
    let off=[(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1)];
    let mut table=[[[0;6];6];6];
    for i in 0..6{
        for (j,&(u,v))in off.iter().enumerate(){
            let x=raw[1+2*i]+raw[0]*u;
            let y=raw[2+2*i]+raw[0]*v;
            table[i][j]=[1,x,y,x*y,y*y,x*x];
        }
    }
    let mut out=Vec::with_capacity(46656);
    for i in 0..46656{
        let mut m=i;let mut points=[[0;6];6];
        for j in (0..6).rev(){points[j]=table[j][m%6];m/=6}
        out.push(rank(points))
    }
    Ok(out)
}
fn main(){
    let mut src=String::new();
    if io::stdin().take(513).read_to_string(&mut src).is_err()||src.len()>512{
        eprintln!("size");std::process::exit(2)
    }
    match stencil(&src){
        Ok(b)=>io::stdout().write_all(&b).unwrap(),
        Err(e)=>{eprintln!("{e}");std::process::exit(2)}
    }
}

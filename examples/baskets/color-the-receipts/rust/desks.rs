//! Enumerate all allocation policies on up to five named retirements.
//! At each node all one-receipt predecessors are already set.
use std::io::{self,BufRead};

fn enumerate(a:&mut [u8], next:usize, histogram:&mut [u64]) {
    if next==a.len(){
        histogram[a[next-1] as usize]+=1;
        return;
    }
    let mut low=0;
    let mut high=next.count_ones() as u8;
    let mut bits=next;
    while bits>0 {
        let j=bits.trailing_zeros();
        let value=a[next^(1<<j)];
        low=low.max(value);
        high=high.min(value+1);
        bits&=bits-1;
    }
    for v in low..=high {
        a[next]=v;
        enumerate(a,next+1,histogram);
    }
}
fn evaluate(line:&str)->Option<String>{
    let mut words=line.split_whitespace();
    match words.next()? {
        "count"=>{
            let n:usize=words.next()?.parse().ok()?;
            if n>5 || words.next().is_some() {return None;}
            let mut a=vec![0;1<<n];
            let mut hist=vec![0;n+1];
            enumerate(&mut a,1,&mut hist);
            Some(hist.iter().map(u64::to_string).collect::<Vec<_>>().join(","))
        }
        "view"=>{
            let n:u32=words.next()?.parse().ok()?;
            if n>17{return None;}
            let policy=words.next()?;
            let arg:u32=words.next()?.parse().ok()?;
            let mut masks=[0u32;2];
            // Repeated or delayed observations set the same bit again.
            for token in words {
                let (desk,id)=token.split_once(':')?;
                let k:u32=id.parse().ok()?;
                if k>=n{return None;}
                let i=match desk {"A"=>0,"B"=>1,_=>return None};
                masks[i]|=1<<k;
            }
            let grant=|s:u32|match policy {
                "owner" if arg<1<<n =>Some((s&arg).count_ones()),
                "reserve"=>Some(arg.min(s.count_ones())),
                "bad"=>Some(u32::from(s.count_ones()==1)),
                _=>None
            };
            let [x,y]=masks;
            let a=grant(x)?;
            let b=y.count_ones()-grant(y)?;
            Some(format!("{a} {b} {} {}", (x&y).count_ones(), (x|y).count_ones()))
        }
        _=>None
    }
}
fn main()->io::Result<()> {
    for line in io::stdin().lock().lines(){
        println!("{}",evaluate(&line?).unwrap_or_else(||"invalid".to_owned()));
    }
    Ok(())
}

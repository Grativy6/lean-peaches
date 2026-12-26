//! Emit a minimal set of observations for a complete, valid two-desk table.
//! Digits are A's grant in numeric subset order. No business records are modified.
use std::io::{self,BufRead};

fn inspect(row:&[u8])->Option<String>{
    let width=row.len();
    if !width.is_power_of_two() || width>512 || row[0]!=0 {return None;}
    let mut answer=String::with_capacity(width);
    for v in 0..width {
        let (mut can_add,mut can_take)=(true,row[v]>0);
        for j in 0..width.trailing_zeros() {
            let neighbor=v^(1<<j);
            let (lo,hi)=if neighbor<v {(neighbor,v)}else{(v,neighbor)};
            if !(row[lo]..=row[lo]+1).contains(&row[hi]) {return None;}
            let higher=if v==hi {row[v]>row[lo]} else {row[hi]==row[v]};
            can_take &= higher;
            can_add &= !higher;
        }
        answer.push(if v==0 {'.'} else if can_take {'-'} else if can_add {'+'} else {'.'});
    }
    Some(answer)
}

fn census(a:&mut [u8],i:usize,frequencies:&mut [u64]){
    if i==a.len(){
        let chars=inspect(a).unwrap();
        let n=chars.bytes().filter(|&c|c!=b'.').count();
        frequencies[n]+=1;
        return;
    }
    let mut lo=0;
    let mut hi=i.count_ones() as u8;
    let mut mask=i;
    while mask!=0{
        let z=a[i^(1<<mask.trailing_zeros())];
        lo=lo.max(z);
        hi=hi.min(z+1);
        mask&=mask-1;
    }
    for v in lo..=hi {
        a[i]=v;
        census(a,i+1,frequencies);
    }
}

fn main()->io::Result<()>{
    for line in io::stdin().lock().lines(){
        let line=line?;
        if let Some(n)=line.strip_prefix("count ").and_then(|t|t.parse::<usize>().ok()).filter(|i|*i<=5) {
            let mut row=vec![0;1<<n];
            let mut f=vec![0u64;row.len()];
            census(&mut row,1,&mut f);
            println!("{}",f.iter().map(u64::to_string).collect::<Vec<_>>().join(","));
        } else if line.bytes().all(|x|x.is_ascii_digit()) && line.len()<=512 {
            let a:Vec<_>=line.bytes().map(|x|x-b'0').collect();
            println!("{}",inspect(&a).unwrap_or_else(||"invalid".to_owned()))
        } else {println!("invalid")}
    }
    Ok(())
}

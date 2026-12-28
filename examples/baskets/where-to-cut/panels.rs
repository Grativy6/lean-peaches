//! Exhaust all endpoint pairings up to 14 changes. Check columns by toggling
//! a single test at each endpoint. Other commands read labelled streams.
#![forbid(unsafe_code)]
use std::io::{self,BufRead};
fn matchings(tag:&mut [u8],pairs:u8,totals:&mut [usize]) {
    if let Some(i)=tag.iter().position(|&x|x==0) {
        tag[i]=pairs+1;
        for j in i+1..tag.len(){
            if tag[j]!=0 {continue;}
            tag[j]=pairs+1;
            matchings(tag,pairs+1,totals);
            tag[j]=0;
        }
        tag[i]=0;
    } else {
        let mut s=0u32;
        let mut seen=0u128;
        for &v in tag.iter(){
            seen|=1u128<<s;
            s^=1<<(v-1);
        }
        assert_eq!(s,0);
        totals[seen.count_ones() as usize]+=1;
    }
}
fn limit(c:u8)->Option<u8>{
    match c{b'G'=>Some(127),b'V'=>Some(15),b'P'|b'W'|b'B'=>Some(3),_=>None}
}
fn cost(c:u8)->u8{
    match c{b'G'|b'V'=>15,b'P'=>3,b'W'=>2,b'B'=>1,_=>unreachable!()}
}
fn required(c:u8)->u128{
    match c{b'G'=>u128::MAX,b'V'=>32767,b'B'=>3,_=>7}
}
fn support(c:u8,x:u8)->u128{
    if c==b'G'{
        let mut hits=1u128<<x;
        for i in 0..7 {hits|=1u128<<(x^(1<<i));}
        return hits;
    }
    if x==0{return 0;}
    match c{b'W'=>[3,5,6][x as usize-1],b'B'=>[3,1,2][x as usize-1],_=>1u128<<(x-1)}
}
fn end(c:u8,rows:impl Iterator<Item=u8>)->Option<usize>{
    let mut got=support(c,0);
    for (i,x) in rows.enumerate(){
        got|=support(c,x);
        if got==required(c){return Some(i+1);}
    }
    None
}
fn scope(name:&str)->Option<(u8,u8)>{
    match name{"GG"|"VV"|"PP"|"WW"|"BB"|"PW"|"WP"=>Some((name.as_bytes()[0],name.as_bytes()[1])),_=>None}
}
fn num(s:&str)->Option<usize>{
    let n=s.parse::<usize>().ok()?;
    (n.to_string()==s).then_some(n)
}
fn run(line:&str)->Option<String>{
    let mut it=line.split_ascii_whitespace();
    match it.next()?{
        "pair"=>{
            let k=num(it.next()?)?;
            if !(1..=7).contains(&k)||it.next().is_some(){return None}
            let mut ans=vec![0;2*k+1];matchings(&mut vec![0;2*k],0,&mut ans);
            Some(ans.iter().map(usize::to_string).collect::<Vec<_>>().join(","))
        }
        "marks"=>{
            let (x,y)=scope(it.next()?)?;
            let n=num(it.next()?)?;
            if n>60 || it.next().is_some(){return None}
            let mut known=0;let mut either=0;
            for i in 0..=n{
                let a=cost(x)as usize;let b=cost(y)as usize;
                let left=i>=a && n-i>=b;
                let right=i>=b && n-i>=a;
                if left{known+=1;}
                if left||right{either+=1;}
            }
            Some(format!("{} {}",known+1,either+1))
        }
        "cut"=>{
            let (x,y)=scope(it.next()?)?;
            let mut rows=vec![];
            for token in it{
                let v=num(token)?;
                if v>limit(x)? as usize || rows.len()>=60{return None}
                rows.push(v as u8);
            }
            if let (Some(lo),Some(back))=(end(x,rows.iter().copied()),end(y,rows.iter().rev().copied())){
                if lo+back<=rows.len(){return Some(format!("{} {}",lo,rows.len()-back));}
            }
            Some("-".to_string())
        }
        _=>None,
    }
}
fn main()->io::Result<()>{
    for q in io::stdin().lock().lines(){
        println!("{}",run(&q?).unwrap_or_else(||"invalid".to_string()));
    }
    Ok(())
}

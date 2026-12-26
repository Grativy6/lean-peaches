//! Check one complete policy, and emit the forced views behind its first omission.
//! Order is integer mask order. The empty mask always has grant zero.
use std::io::{self, BufRead};

fn direction(h:&[i32],v:usize,j:usize) -> i32 { h[v^(1<<j)]-h[v] }
fn bend(h:&[i32],v:usize,n:usize)->bool{
    (1..n).any(|j|direction(h,v,j)!=direction(h,v,0))
}

fn run(text:&str) -> Option<String> {
    let len=text.len();
    if !len.is_power_of_two() || len>512 || !text.bytes().all(|x|x.is_ascii_digit()){return None;}
    let n=len.trailing_zeros() as usize;
    let h:Vec<_>=text.bytes().enumerate().map(|(v,c)|2*i32::from(c-b'0')-v.count_ones() as i32).collect();
    if h[0]!=0 || (0..len).any(|v| (0..n).any(|i|direction(&h,v,i).abs()!=1)){return None;}
    let needed=(1..len).filter(|&v|!bend(&h,v,n)).count();
    let Some(x)=(1..len).find(|&v|bend(&h,v,n)) else {
        return Some(format!("{needed} all"));
    };
    let up:Vec<_>=(0..n).filter(|&i|direction(&h,x,i)>0).collect();
    let down:Vec<_>=(0..n).filter(|&i|direction(&h,x,i)<0).collect();
    let mut evidence=vec![x];
    for &i in &up {
        for &j in &down{
            let y=x^(1<<i)^(1<<j);
            // Every square with opposite directions determines another non-extremum.
            assert_eq!(h[x],h[y]);
            assert!(bend(&h,y,n) && !evidence.contains(&y));
            evidence.push(y);
        }
    }
    assert!(evidence.len()>=n && needed+evidence.len()<=len);
    Some(format!("{needed} {} {} {}",up.len(),down.len(),
          evidence.iter().map(usize::to_string).collect::<Vec<_>>().join(",")))
}

fn main()->io::Result<()>{
    for line in io::stdin().lock().lines(){println!("{}",run(&line?).unwrap_or_else(||"invalid".into()));}
    Ok(())
}

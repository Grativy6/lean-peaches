//! Track linked shipments without seeing the private direction or price.
//! A surviving bit denotes an exceptional receipt with at least one
//! compatible history in the chosen scope. Zero means no explanation fits.
use std::io::{self, BufRead};

fn num(x: &str) -> Option<u64> {
    if x.is_empty() || x.len()>20 || !x.bytes().all(|b| b.is_ascii_digit()) ||
        (x.starts_with('0') && x.len()>1) { return None; }
    x.parse().ok()
}

fn solve(line:&str)->Option<String>{
    let mut args=line.split_ascii_whitespace();
    let n=num(args.next()?)?;
    if !(3..=64).contains(&n) {return None}
    let available=u64::MAX>>(64-n);
    let mode=args.next()?;
    // lo and hi contain the indices which at the current time could pick
    // the counterclockwise or clockwise neighbor, respectively.
    let mut lo=available;
    let mut hi=available;
    match mode {
        "free"|"held"|"alternate"=>(),
        "clockwise"=>lo=0,
        _=>{
            let (a,b)=mode.split_once('/')?;
            lo=num(a)?;
            hi=num(b)?;
            if (lo|hi)&!available!=0 {return None}
        }
    }
    let mut log=vec![(lo|hi).to_string()];
    for (t,item) in args.enumerate() {
        if t>=1024 {return None}
        if item!="-" {
            let mask=num(item)?;
            if mask.count_ones()!=2 || mask & !available!=0 {return None}
            let a=mask.trailing_zeros() as u64;
            let b=(mask & (mask-1)).trailing_zeros() as u64;
            if a+1==b {
                hi &= 1u64<<a;
                lo &= 1u64<<b;
            } else if a==0 && b+1==n {
                hi &= 1u64<<b;
                lo &= 1u64<<a;
            } else {
                hi=0;
                lo=0;
            }
        }
        let alive=lo|hi;
        log.push(alive.to_string());
        // Time still advances on a hidden shipment.
        match mode {
            "free"=>{ lo=alive; hi=alive; }
            "alternate"=>std::mem::swap(&mut lo,&mut hi),
            _=>()
        }
    }
    Some(log.join(" "))
}
fn main()->io::Result<()>{
    for raw in io::stdin().lock().lines(){
        match solve(&raw?){
            Some(answer)=>println!("{answer}"),
            None=>println!("invalid"),
        }
    }
    Ok(())
}

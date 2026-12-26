//! Enumerate actual prefix allocations, including one extra total occurrence.
//! The detector sees printed marks only. The test harness separately knows the count.
use std::io::{self, BufRead};

fn mark(p:usize,r:usize,q:usize,d:usize,i:usize)->usize{
    let h=r/2;
    if i<h {return i*p+d}
    if i<h+r%2 {return h*p}
    let partner=r-1-i;
    if partner*p+d<q {(partner+1)*p+(d+2)%p}
    else {partner*p+(d+1)%p}
}
#[derive(Default)]
struct Totals { inside:usize, extra:usize, repeated:usize }

fn visit(strips:&[Vec<usize>],r:usize,used:usize,mask:u64,stats:&mut Totals){
    if strips.is_empty(){
        if used<=r{
            assert_eq!(used,mask.count_ones() as usize);
            stats.inside+=1;
        }else{
            stats.extra+=1;
            if used>mask.count_ones() as usize { stats.repeated+=1; }
        }
        return;
    }
    let mut active=mask;
    visit(&strips[1..],r,used,active,stats);
    for (i,&value) in strips[0].iter().enumerate().take(r+1-used) {
        active |= 1u64<<value;
        visit(&strips[1..],r,used+i+1,active,stats);
    }
}
fn evaluate(input:&str)->Option<String>{
    let mut parts=input.split_whitespace();
    let p:usize=parts.next()?.parse().ok()?;
    let r:usize=parts.next()?.parse().ok()?;
    let q:usize=parts.next()?.parse().ok()?;
    if !(3..=6).contains(&p)||!(2..=10).contains(&r)||q>(r/2-1)*p||parts.next().is_some(){return None}
    let strips:Vec<Vec<_>>=(0..p).map(|d|(0..r).map(|i|mark(p,r,q,d,i)).collect()).collect();
    let mut stats=Totals::default();
    visit(&strips,r,0,0,&mut stats);
    let sequence=strips.iter().flatten().map(|x|x.to_string()).collect::<Vec<_>>().join(",");
    Some(format!("{} {} {} {}",stats.inside,stats.extra,stats.repeated,sequence))
}
fn main()->io::Result<()>{
    for line in io::stdin().lock().lines() {
        println!("{}",evaluate(&line?).unwrap_or_else(||"invalid".to_owned()));
    }
    Ok(())
}

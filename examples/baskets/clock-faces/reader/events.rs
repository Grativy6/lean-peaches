//! Enumerate the two sets of reporting events by bisection on clearance.
use std::io::{self,Read};
const T:i128=2_000_000_000;
fn label(t:i128,k:i128)->[i128;2] {
    let d=1396*T;
    let w=d-497*t;
    let x=641*d-w;
    let y=148*d+w;
    let z=396*d-w;
    let h=438*d+w;
    let l=308*x-379*y;
    let r=874*h+1078*z;
    let den=2*(x*h+y*z);
    let round=|n:i128|(2*k*n+den).div_euclid(2*den);
    [round(z*l+x*r),round(h*l-y*r)]
}
fn ellipse(t:i128) -> [i128;2] {
    let d=100_000_000*T*T - 200_000*T*t + 150*t*t;
    let x=3_836_648*T*T + 110_346_489*t*T - 89_375*t*t;
    let y=37_934_910*T*T + 45_110_760*t*T - 84_490*t*t;
    [(20*x+d)/(2*d)+8440, (20*y+d)/(2*d)-870]
}
fn before(c:usize,j:i128,second:bool) -> i128 {
    let (mut l,mut h)=(0,T);
    while h-l>1 {
        let m=(l+h)/2;
        let x=if second {ellipse(m)} else {label(m,10)};
        if x[c]>j {h=m} else {l=m}
    }
    l
}
fn main(){
    let mut b=String::new();
    if io::stdin().take(65).read_to_string(&mut b).is_err()||b.len()>64{
        eprintln!("size");std::process::exit(2)
    }
    let n=match b.trim().parse::<u32>(){Ok(n) if n<=9=>n,_=>{eprintln!("precision");std::process::exit(2)}};
    let width=T/10i128.pow(n);
    let stamp=|t:i128| (t+width/2)/width;
    let mut events=Vec::new();
    assert_eq!(label(0,10),ellipse(0));
    assert_eq!(label(T,10),ellipse(T));
    for c in 0..2 {
        for j in label(0,10)[c]..label(T,10)[c] {
            events.push((before(c,j,false),before(c,j,true),if c==0{'x'}else{'y'},j));
        }
    }
    events.sort();
    for (t,u,c,j) in events {println!("{c} {j} {} {}",stamp(t),stamp(u))}
}

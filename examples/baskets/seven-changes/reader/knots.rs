//! Bracket quadratic interpolation curvatures from pivot-arm secant slopes.
use std::io::{self, Read};
const SCALE: i128 = 1_000_000;
fn position(t: i128, n: i128, axis: usize) -> (i128,i128) {
    let d=1396*n;
    let w=d-497*t;
    let x=641*d-w;
    let y=148*d+w;
    let z=396*d-w;
    let h=438*d+w;
    let l=308*x-379*y;
    let r=874*h+1078*z;
    let den=2*(x*h+y*z);
    ([z*l+x*r,h*l-y*r][axis],den)
}
fn secant(i: i128,j: i128,n: i128,axis: usize) -> i128 {
    let (p,u)=position(i,n,axis);
    let (q,v)=position(j,n,axis);
    ((q*u-p*v)*n*SCALE).div_euclid((j-i)*u*v)
}
fn main(){
    let mut text=String::new();
    if io::stdin().take(30).read_to_string(&mut text).is_err() || text.len()>29 {
        std::process::exit(2)
    }
    let n=match text.trim().parse::<i128>() {Ok(n) if (2..=16).contains(&n)=>n, _=>std::process::exit(2)};
    for d in 0..2 {
        for i in 0..n {
            for j in i+1..n {
                for k in j+1..=n {
                    let a=secant(i,j,n,d);
                    let b=secant(j,k,n,d);
                    let (lo,hi)=((b-a-1)*n,(b-a+1)*n);
                    let bottom=if d==0 {1000} else {-10000};
                    let top=if d==0 {10000} else {100};
                    assert!(lo>bottom*(k-i) && hi<top*(k-i));
                    println!("{d} {i} {j} {k} {a} {b}");
                }
            }
        }
    }
}

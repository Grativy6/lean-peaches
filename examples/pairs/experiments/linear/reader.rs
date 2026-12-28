// The clipped even test is algebraic. The remaining cases use signed differences.
use std::io::{self,Write};
fn gcd(mut a:usize,mut b:usize)->usize{
    while b!=0{(a,b)=(b,a%b);}
    a
}
fn allowed(t:usize,w:usize,a:usize,b:usize)->bool{
    gcd(t,w)==1&&a%t==0&&b%w==0&&gcd(a/t,2*w)==1&&gcd(b/w,2*t)==1
}
fn direct(d:usize,n:usize,m:usize,a:usize,b:usize)->bool{
    for y in 0..n.min(d+1){
        let target=(b*y)%m;
        for x in 0..=d-y{
            if x==0&&y==0{continue}
            let v=a*x%m;
            if target==v||(target+v)%m==0{return false}
        }
    }
    true
}
fn test(d:usize,n:usize,extra:usize,out:&mut impl Write)->io::Result<()>{
    let h=n.min(d+1);
    let m=h*(d+1)-h*h/2+extra;
    let clipped=h%2==0&&h<d+1&&extra==0;
    assert!((1..=128).contains(&m));
    for a in 0..m{
        let mut answer=0u128;
        for b in 0..m{
            let yes=if clipped{allowed(h/2,d+1-h/2,a,b)}else{direct(d,n,m,a,b)};
            if yes{answer|=1u128<<b;}
        }
        writeln!(out,"{d} {n} {m} {a} {answer}")?;
    }
    Ok(())
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for n in 1..=17{
        for d in 0..=15{test(d,n,0,&mut out)?;}
    }
    for extra in 1..=2{test(5,4,extra,&mut out)?;}
    out.flush()
}

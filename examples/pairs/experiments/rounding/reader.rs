//! Work in multiples of 1/(36000 p) metre. Solve for the two bounded
//! coefficients, then evaluate the quadratic at the actual coordinates.
use std::io::{self, Write};

fn evaluate(q:i64, s:i64, x:i64,y:i64,z:i64)->i64{
    // q holds 740*p times the signed circle parameter.
    // s holds 90000*p times the extra measurement in metres.
    let h=(27-8*x-2*z)*(7+2*z);
    let twice_g=9*x-2*(x*x+y*y+z*z);
    let num=(2*h+63*twice_g)*q*90000+twice_g*8100*740*s;
    let den=2*8100*740*90000/36000;
    assert_eq!(num%den,0);
    num/den
}
fn main(){
    let mut out=io::BufWriter::new(io::stdout().lock());
    for p in (1i64..=10).rev(){
        for target in (-1200*p..=1200*p).rev(){
            // Use the extra measurement first. Pay the remainder on the circle.
            let s=target.clamp(-90*p,360*p);
            let q=target-s;
            if q.abs()>740*p {continue}
            let y=evaluate(q,s,3,1,1);
            assert_eq!(target,y);
            let units=y.abs();
            let (whole,rem)=(units/36,units%36);
            let nearest=if rem<18{whole}else{whole+1};
            let outward=if rem==0{whole}else{whole+1};
            let ok=i64::from(100*y.abs()<=3*36000*p);
            let visible=i64::from(nearest<=30*p);
            let safe=i64::from(nearest<30*p);
            let upper=i64::from(outward<=30*p);
            writeln!(out,"{p} {target} {y} {nearest} {outward} {ok} {visible} {safe} {upper}").unwrap()
        }
    }
}

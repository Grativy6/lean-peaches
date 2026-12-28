//! Read one clock ledger. Each of the 25 rows gives i, Xh,Yh,Zh, Xe,Ye,Ze.
//! Coordinates are homogeneous. Recheck both moving lines, the two fixed
//! conics, and all nearest reports using exact signed integers.
use num_bigint::BigInt as Z;
use std::io::{self,Read};
use std::str::FromStr;

fn number(s: &str) -> Result<Z, &'static str> {
    if s.len() > 90 || s.is_empty() || s.starts_with('+') {return Err("number");}
    Z::from_str(s).map_err(|_| "number")
}
fn conic(c:&[Z], p:&[Z]) -> Z {
    let (x,y,t) = (&p[0],&p[1],&p[2]);
    &c[0]*x*x + &c[1]*x*y + &c[2]*y*y + &c[3]*x*t + &c[4]*y*t + &c[5]*t*t
}
fn valid_joint(i:i64,p:&[Z])->bool{
    let (x,y,t)=(&p[0],&p[1],&p[2]);
    let a=67008;
    let w=a-497*i;
    let u=641*a-w; let v=148*a+w; let s=396*a-w; let l=438*a+w;
    (x*2+379*t)*v+(y*2-308*t)*u==Z::from(0) &&
      (x*2-874*t)*l-(y*2+1078*t)*s==Z::from(0)
}
fn rounded(x:&Z,z:&Z,scale:i64)->Result<Z,&'static str>{
    let n=x*scale;
    let m=(&n%z)*2i64;
    if m==*z || m == -z {return Err("tie");}
    Ok(n/z + if m > *z {1i64} else if m < -z {-1} else {0})
}
fn read(src:&str) -> Result<String,&'static str>{
    let mut lines=src.lines();
    let h:Vec<Z>=[290,-1623,-245,-198825,274110,-131857839].into_iter().map(Z::from).collect();
    let e:Vec<Z>=["-34842526563720703125000000000",
        "-130257568359375000000000000000",
        "-3105468750000000000000000000000",
        "679324645299836401367187500000000",
        "-1971002281335449218750000000000000",
        "-705506244956354464552591371888110387"].into_iter().map(number).collect::<Result<_,_>>()?;
    let mut out=String::new();
    for i in (0..=48).filter(|t|t%4==0||t%3==0){
        let s=lines.next().ok_or("missing row")?;
        let row:Vec<Z>=s.split_ascii_whitespace().map(number).collect::<Result<_,_>>()?;
        if row.len()!=7 || row[0]!=Z::from(i){return Err("schedule");}
        let (p,q)=row[1..].split_at(3);
        if p[2]<=Z::from(0)||q[2]<=Z::from(0){return Err("denominator");}
        if !valid_joint(i,p){return Err("arms");}
        if conic(&h,p)!=Z::from(0)||conic(&e,q)!=Z::from(0){return Err("curve");}
        let mut scale=1i64;
        for d in 0..=12{
            let mut bits=String::new();
            for j in 0..=1{
                let x=rounded(&p[j],&p[2],scale)?;
                let y=rounded(&q[j],&q[2],scale)?;
                bits.push(if x==y {'='}else{'!'});
            }
            if d<12 && bits!="==" {return Err("separated");}
            out.push_str(&format!("{i} {d} {bits}\n"));scale*=10;
        }
    }
    if lines.next().is_some(){return Err("extra row");}
    Ok(out)
}
fn main(){
    let mut data=String::new();
    if io::stdin().take(16_385).read_to_string(&mut data).is_err()||data.len()>16_384{
        eprintln!("size or encoding");std::process::exit(2)
    }
    match read(&data){
        Ok(s)=>print!("{s}"),
        Err(reason)=>{eprintln!("{reason}");std::process::exit(2)}
    }
}

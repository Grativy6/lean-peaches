//! Check one fixed schedule. Independent numerator expansion in tick coordinates.
//! Input lines are digits, time numerator, time denominator. Output x and y labels.
use num_bigint::BigInt as Z;
use std::io::{self,Read};
fn rounded(x:&Z,z:&Z,scale:i64)->Result<Z,&'static str>{
    let n=x*scale;
    let m=(&n%z)*2i64;
    if m==*z || m == -z {return Err("tie");}
    Ok(n/z + if m > *z {1i64} else if m < -z {-1} else {0})
}

fn read(raw:&str) -> Result<String,&'static str>{
    let mut out=String::new();
    let mut previous:Option<(Z,Z)>=None;
    let mut precision=None;
    for line in raw.lines(){
        let mut words=line.split_ascii_whitespace();
        let digits=words.next().ok_or("digits")?.parse::<u32>().map_err(|_|"digits")?;
        if digits>15||precision.is_some_and(|d|d!=digits){return Err("precision")}
        precision=Some(digits);
        let a=words.next().ok_or("numerator")?.parse::<Z>().map_err(|_|"number")?;
        let b=words.next().ok_or("denominator")?.parse::<Z>().map_err(|_|"number")?;
        if words.next().is_some()||a<Z::from(0)||b<=Z::from(0)||a>b{return Err("fraction")}
        if let Some((s,t))=previous{
            if &s*&b>=&a*&t{return Err("order")}
        }
        let u=&b*&b;let v=&a*&b;let w=&a*&a;
        let x=1117906717836720i64*&u+938082390840i64*&v+220085019i64*&w;
        let y=(-114726784278288i64)*&u+652213807728i64*&v-119305347i64*&w;
        let d=1324473818080i64*&u-620267928i64*&v-988036i64*&w;
        let k=10i64.pow(digits);
        out.push_str(&format!("{} {}\n",rounded(&x,&d,k)?,rounded(&y,&d,k)?));
        previous=Some((a,b));
    }
    if out.is_empty(){return Err("empty")}
    Ok(out)
}
fn main(){
    let mut data=String::new();
    if io::stdin().take(16_385).read_to_string(&mut data).is_err() || data.len()>16_384{
        eprintln!("size or encoding");std::process::exit(2)
    }
    match read(&data){
        Ok(s)=>print!("{s}"),
        Err(reason)=>{eprintln!("{reason}");std::process::exit(2)}
    }
}

//! Recheck the 49-row ledger. Homogeneous coordinates for the original
//! arc and the replacement ellipse are followed by either three old-ellipse
//! coordinates or a single dash requesting a whole-square exclusion.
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
fn miss(c:&[Z],p:&[Z])->Result<bool,&'static str>{
    let g=100_000_000_000i64;
    let x=rounded(&p[0],&p[2],g)?*2i64;
    let y=rounded(&p[1],&p[2],g)?*2i64;
    let t=Z::from(2*g);
    // Verify both derivative signs throughout the box by checking the
    // extrema of each affine derivative at all four corners.
    for i in [-1i64,1]{
        for j in [-1i64,1]{
            let xx=&x+i;let yy=&y+j;
            let dx=&c[0]*2i64*&xx+&c[1]*&yy+&c[3]*&t;
            let dy=&c[2]*2i64*&yy+&c[1]*&xx+&c[4]*&t;
            if dx<=Z::from(0)||dy>=Z::from(0){return Err("derivative");}
        }
    }
    Ok(conic(c,&[x+1i64,y-1i64,t])<Z::from(0))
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
    let alt:Vec<Z>=["-950606759562500000000000000000000",
        "-26128187500000000000000000000000000",
        "-302375000000000000000000000000000000",
        "64036831773708408750000000000000000000",
        "-188328643681875000000000000000000000000",
        "-69326980413825972810059832129835615514887"].into_iter().map(number).collect::<Result<_,_>>()?;
    let mut out=String::new();
    for i in 0..=48i64{
        let s=lines.next().ok_or("missing row")?;
        let excluded=s.ends_with(" -");
        let body=s.strip_suffix(" -").unwrap_or(s);
        let row:Vec<Z>=body.split_ascii_whitespace().map(number).collect::<Result<_,_>>()?;
        if row.len()!=(if excluded{7}else{10}) || row[0]!=Z::from(i){return Err("schedule");}
        let (p,q)=row[1..7].split_at(3);
        if p[2]<=Z::from(0)||q[2]<=Z::from(0){return Err("denominator");}
        if !valid_joint(i,p){return Err("arms");}
        if conic(&h,p)!=Z::from(0)||conic(&alt,q)!=Z::from(0){return Err("curve");}
        if excluded != miss(&e,p)? {return Err("mark");}
        if !excluded {
            let prior=&row[7..];
            if prior[2]<=Z::from(0)||conic(&e,prior)!=Z::from(0){return Err("old curve");}
            for j in 0..=1{
                if rounded(&p[j],&p[2],100_000_000_000)?!=rounded(&prior[j],&prior[2],100_000_000_000)?{return Err("old report");}
            }
        }
        out.push_str(if excluded{"MISS\n"}else{"MEET\n"});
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
    if io::stdin().take(65_537).read_to_string(&mut data).is_err()||data.len()>65_536{
        eprintln!("size or encoding");std::process::exit(2)
    }
    match read(&data){
        Ok(s)=>print!("{s}"),
        Err(reason)=>{eprintln!("{reason}");std::process::exit(2)}
    }
}

//! Independent bisection in vertex-index coordinates. One signed little-endian
//! i64 per row in increasing precision and row order. Uses only std.
use std::io::{self, Read, Write};

type Conic = [i128; 6];
const H: Conic = [290, -1623, -245, -198825, 274110, -131857839];
const E: Conic = [
    -284039262010000, -1070470000000000, -25440000000000000,
    5562384214312451800, -16143578182700000000, -5778266635398730000881
];

fn value(c: &Conic, i: i128, j: i128, k: i128) -> i128 {
    let [a,b,t,d,e,f]=*c;
    let (x,y,z)=(i*2+1,j*2+1,k*2);
    x*(a*x+b*y)+y*(t*y+e*z)+z*(d*x+f*z)
}

fn crossing(c:&Conic, j:i128, k:i128) -> Result<i128, &'static str> {
    let (mut l,mut r)=(838*k,852*k-1);
    if value(c,l,j,k)>=0 || value(c,r,j,k)<=0 {return Err("bracket")}
    while r-l>1 {
        let m=(l+r)/2;
        let f=value(c,m,j,k);
        if f==0 {return Err("vertex")}
        if f<0 {l=m} else {r=m}
    }
    Ok(l)
}

fn read(delta:i128) -> Result<Vec<u8>,String> {
    if !(-10_000_000..=10_000_000).contains(&delta) {return Err("constant".into())}
    let mut e=E;
    e[5]+=delta;
    let mut out=Vec::new();
    for n in 0..=6 {
        let k=10i128.pow(n);
        let l=(-86620651*k-500000).div_euclid(1000000)-1;
        let h=(-86168726*k+500000).div_euclid(1000000);
        for v in l..=h {
            let i=crossing(&H,v,k)?;
            let j=crossing(&e,v,k)?;
            if i!=j {return Err(format!("mismatch {n} {v} {i} {j}"))}
            out.extend_from_slice(&i64::try_from(i).map_err(|_|"range")?.to_le_bytes());
        }
    }
    Ok(out)
}

fn main() {
    let mut raw=String::new();
    if io::stdin().take(65).read_to_string(&mut raw).is_err() || raw.len()>64 {
        eprintln!("input"); std::process::exit(2)
    }
    let result=raw.trim().parse::<i128>().map_err(|_|String::from("integer")).and_then(read);
    match result {
        Ok(bytes)=>io::stdout().write_all(&bytes).unwrap(),
        Err(msg)=>{eprintln!("{msg}");std::process::exit(2)}
    }
}

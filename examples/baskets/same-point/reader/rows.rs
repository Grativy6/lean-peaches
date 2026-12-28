//! Independent bisection on the common lattice. One signed little-endian
//! i64 per row in ascending row order. Uses only std.
use std::io::{self, Read, Write};

type Conic = [i128; 6];
const H: Conic = [290, -1623, -245, -198825, 274110, -131857839];
const E: Conic = [
    -217965913270000, -2625740000000000, -36910000000000000,
    7903944368324118600, -23137869563400000000, -8435200618331819340687
];

fn value(c: &Conic, i: i128, j: i128, k: i128) -> i128 {
    let [a,b,t,d,e,f]=*c;
    let (x,y,z)=(i,j,k);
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
    let k=2_000_000;
    for v in -173_241_303..= -172_337_451 {
        let i=crossing(&H,v,k)?;
        let j=crossing(&e,v,k)?;
        if i!=j {return Err(format!("mismatch {v} {i} {j}"))}
        out.extend_from_slice(&i64::try_from(i).map_err(|_|"range")?.to_le_bytes());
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

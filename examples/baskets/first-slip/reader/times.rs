//! Enter one or more fractions of the clearance range, each expressed
//! in 10^-33 units. Output the two nearest ten-place integers per row.
use num_bigint::BigInt as Z;
use std::io::{self, Read};
use std::str::FromStr;

fn read(raw: &str) -> Result<String, &'static str> {
    let mut answer=String::new();
    let grid=Z::from(10).pow(33);
    let base=&grid*1396i64;
    for line in raw.lines() {
        if line.len()>34 || !line.bytes().all(|b|b.is_ascii_digit()) {
            return Err("format")
        }
        let t=Z::from_str(line).map_err(|_|"integer")?;
        if t>grid {return Err("range")}
        let w=&base-497i64*t;
        let x=&base*641i64-&w;
        let y=&base*148i64+&w;
        let z=&base*396i64-&w;
        let h=&base*438i64+&w;
        // Intersect the two pivot lines in homogeneous coordinates.
        let l=308i64*&x-379i64*&y;
        let r=874i64*&h+1078i64*&z;
        let den=2i64*(&x*&h+&y*&z);
        let u=&z*&l+&x*&r;
        let v=&h*&l-&y*&r;
        let round=|n:Z| -> Result<Z,&'static str> {
            let a=n*10_000_000_000i64;
            let b=(&a%&den)*2i64;
            if b==den || b== -&den {return Err("tie")}
            Ok(a/&den+if b>den {1i64} else if b< -&den {-1} else {0})
        };
        answer.push_str(&format!("{} {}\n",round(u)?,round(v)?));
    }
    if answer.is_empty() {return Err("empty")}
    Ok(answer)
}

fn main() {
    let mut input=String::new();
    if io::stdin().take(1_000_001).read_to_string(&mut input).is_err() || input.len()>1_000_000 {
        eprintln!("size or encoding");std::process::exit(2)
    }
    match read(&input) {
        Ok(s)=>print!("{s}"),
        Err(e)=>{eprintln!("{e}");std::process::exit(2)}
    }
}

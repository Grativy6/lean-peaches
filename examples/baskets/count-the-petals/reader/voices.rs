//! Check minimum groups using only the 31 failing supersets.
//! Each x label has a set of ellipses that can carry it after a Y4 erasure.
use std::io::{self,Read,Write};

fn reject() -> ! {
    eprintln!("expected 31 distinct, mutually incomparable masks in 0..2048");
    std::process::exit(2)
}
fn main() {
    let mut input=String::new();
    if io::stdin().take(513).read_to_string(&mut input).is_err() || input.len()>512 {reject()}
    let mut table=Vec::<u16>::new();
    for w in input.split_whitespace() {
        if !w.bytes().all(|x|x.is_ascii_digit()){reject()}
        let m=w.parse::<u16>().unwrap_or_else(|_|reject());
        if m>=2048 || m.count_ones()<5 || table.iter().any(|&t|t&m==t||t&m==m){reject()}
        table.push(m);
    }
    if table.len()!=31 {reject()}
    let mut compatible=[0u32;2048];
    for (m,answer) in compatible.iter_mut().enumerate() {
        for (i,&w) in table.iter().enumerate() {
            if m&(w as usize)==m {*answer|=1<<i}
        }
    }
    let mut out=io::BufWriter::new(io::stdout().lock());
    for n in 4..=5usize {
        for whole in 0..2048usize {
            if whole.count_ones() as usize!=n+4 || compatible[whole]!=0 {continue}
            let mut private=whole;
            while private!=0 {
                let mut left=private;
                if private.count_ones() as usize==n {
                    while left!=0 {
                        let label=1usize<<left.trailing_zeros();
                        if compatible[whole^label]==0 {break}
                        left^=label;
                    }
                    if left==0 {writeln!(out,"{n} {} {private}",whole^private).unwrap()}
                }
                private=(private-1)&whole;
            }
        }
    }
    out.flush().unwrap();
}

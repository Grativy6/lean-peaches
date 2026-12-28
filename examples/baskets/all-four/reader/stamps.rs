//! Determine which seven-element witnesses survive in each selection.
//! Bits 0..10 are x and 11..14 are y. This reader handles 0..11 clock places.
use std::io::{self, Read, Write};
fn main(){
    let mut w=String::new();
    if io::stdin().take(32).read_to_string(&mut w).is_err() || w.len()>31 {
        std::process::exit(2);
    }
    let n=match w.trim().parse::<u32>() {Ok(n) if n<=11 => n, _=>std::process::exit(2)};
    let mut table=[false;32768];
    if n>=8 {
        for i in 0..9 {
            for j in i+1..10 {
                for k in j+1..11 {
                    let core=(1<<i)|(1<<j)|(1<<k);
                    for extra in 0..2048 {table[0x7800|core|extra]=true}
                }
            }
        }
    }
    let mut out=io::BufWriter::new(io::stdout().lock());
    for (bits,ok) in table.iter().enumerate(){
        if *ok {writeln!(out,"forced").unwrap();continue}
        if n<8 {writeln!(out,"coarse").unwrap();continue}
        if (bits&2047).count_ones()<3 {writeln!(out,"line").unwrap();continue}
        let index=(bits>>11).trailing_ones()+1;
        assert!(index<=4);
        writeln!(out,"Y{index}").unwrap();
    }
    out.flush().unwrap();
}

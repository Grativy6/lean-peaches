//! Each call selects the upstream wiring of Y1 and Y2, in print order.
//! 0 and 1 stand for the two distinct legal values. 2 is one other value.
//! Other labels stay clean. A wire can supply multiple printed slots.
use std::io::{self, Read, Write};
fn invalid() -> ! { std::process::exit(2) }
fn main() {
    let mut s=Vec::new();
    if io::stdin().take(8).read_to_end(&mut s).is_err() { invalid() }
    let n=s.len()/2;
    if !(1..=3).contains(&n) || s.len()!=2*n {invalid()}
    // Alphabet is local to each event. Use restricted-growth strings.
    for group in s.chunks(n) {
        let mut fresh=b'a';
        for &x in group {
            if x<b'a'||x>fresh {invalid()}
            if x==fresh {fresh+=1}
        }
    }
    let mut out=io::BufWriter::new(io::stdout().lock());
    for word in 0..3usize.pow(s.len() as u32) {
        let mut digits=word;let mut good=true;
        let mut charges=[0,0];
        for group in s.chunks(n) {
            let mut stored=[None;3];
            for &ch in group {
                let x=digits%3; digits/=3;
                let slot=&mut stored[(ch-b'a')as usize];
                match slot {
                    Some(y)=>good &= x==*y,
                    None=>{
                        *slot=Some(x);
                        for (i,v) in charges.iter_mut().enumerate() {
                            *v+=usize::from(i!=x);
                        }
                    }
                }
            }
        }
        if good {writeln!(out,"{word} {} {}",charges[0],charges[1]).unwrap()}
        else {writeln!(out,"{word} - -").unwrap()}
    }
}

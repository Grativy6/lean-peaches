//! Each letter is one exact scalar measurement with a fixed time and axis tag.
//! Times must lie on the sweep, distinct within each coordinate.
//! Print the number of eight-reading witnesses inside every subset, in mask order.
use std::io::{self, Read, Write};
fn main() {
    let mut steps = Vec::new();
    if io::stdin().take(17).read_to_end(&mut steps).is_err() || steps.is_empty()
        || steps.len() > 16 || steps.iter().any(|b| !matches!(b,b'x' | b'y')) {
        std::process::exit(2);
    }
    let size = 1_usize << steps.len();
    let mut counts = vec![0_u32; size];
    for i in 0..size {
        if i.count_ones() != 8 {continue}
        let mut x = 0;
        for (j, b) in steps.iter().enumerate() {
            if i & (1<<j) != 0 && *b==b'x' {x+=1}
        }
        if !(3..=5).contains(&x) {continue}
        let free = (size-1)^i;
        let mut more = free;
        loop {
            counts[more|i]+=1;
            if more == 0 {break}
            more=(more-1)&free;
        }
    }
    let mut out=io::BufWriter::new(io::stdout().lock());
    for n in counts {writeln!(out,"{n}").unwrap();}
    out.flush().unwrap();
}

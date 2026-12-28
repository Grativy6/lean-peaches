//! Enumerate the triples from the 31 losing supersets alone.
//! Store a set of compatible ellipse indices per observer and intersect the sets.
use std::io::{self, Read, Write};

fn invalid() -> ! {
    eprintln!("expected 31 distinct proper eleven-bit masks with no containments");
    std::process::exit(2)
}

fn main() {
    let mut text = String::new();
    if io::stdin().take(513).read_to_string(&mut text).is_err() || text.len() > 512 {
        invalid()
    }
    let mut supersets = Vec::<u16>::new();
    for word in text.split_whitespace() {
        if !word.bytes().all(|b| b.is_ascii_digit()) {invalid()}
        let m = word.parse::<u16>().unwrap_or_else(|_| invalid());
        if m >= 2048 || m.count_ones() < 5 || supersets.iter().any(|&s| s&m == m || s&m == s) {
            invalid()
        }
        supersets.push(m)
    }
    if supersets.len() != 31 {invalid()}
    let mut rows = Vec::new();
    for m in 0u16..2048 {
        if m.count_ones() != 5 {continue}
        let mut compatible = 0u32;
        for (i,&s) in supersets.iter().enumerate() {
            if s&m == m {compatible |= 1u32 << i}
        }
        if compatible != 0 {rows.push((m,compatible))}
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    for (i,&(a,x)) in rows.iter().enumerate() {
        for (j,&(b,y)) in rows.iter().enumerate().skip(i+1) {
            if x&y == 0 {continue}
            for &(c,z) in &rows[j+1..] {
                if x&z != 0 && y&z != 0 && x&y&z == 0 {
                    writeln!(out,"{a} {b} {c}").unwrap();
                }
            }
        }
    }
    out.flush().unwrap()
}

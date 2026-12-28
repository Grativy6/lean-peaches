//! Reconstruct the teams from ellipses that survive an omitted observer.
//! No winning-five list enters this program.
use std::io::{self, Read, Write};

fn bad() -> ! {
    eprintln!("expected 31 distinct incomparable masks on eleven labels");
    std::process::exit(2)
}

fn main() {
    let mut input=String::new();
    if io::stdin().take(513).read_to_string(&mut input).is_err() || input.len()>512 { bad() }
    let mut rivals=Vec::<u16>::new();
    for s in input.split_whitespace() {
        if !s.bytes().all(|c| c.is_ascii_digit()) { bad() }
        let r=s.parse::<u16>().unwrap_or_else(|_|bad());
        if r>=2048 || r.count_ones()<5 || rivals.iter().any(|&b| r&b==r || r&b==b) { bad() }
        rivals.push(r);
    }
    if rivals.len()!=31 { bad() }
    let fails=|s:u16| rivals.iter().any(|&r|s&r==s);
    let mut out=io::BufWriter::new(io::stdout().lock());
    for u in 0u16..2048 {
        if u.count_ones()!=8 || fails(u) {continue}
        let labels:Vec<u16>=(0..11).map(|i|1<<i).filter(|p|u&p!=0).collect();
        let mut teams=Vec::new();
        for core in 0u16..2048 {
            if core&u!=core || core.count_ones()!=4 {continue}
            let rows:Vec<u16>=labels.iter().filter(|&&p|core&p==0).map(|p|core|p).collect();
            if rows.iter().all(|&x| fails(u^(x^core))) {
                teams.push((core,rows));
            }
        }
        let n=teams.len();
        for (rank,(c,rows)) in teams.iter().enumerate() {
            // Count which common label becomes private in another team.
            let marker=teams.iter().fold(0u16,|m,(other,_)|m|(c&!other));
            let spot=if marker==0 {0} else {marker.trailing_zeros()+1};
            let tag=match spot {2|9=>1, 3=>2, 5=>3, 7=>4, 8=>5, 10=>6, 11=>7, _=>0};
            for &x in rows {
                let mut missing=0;
                if n>1 {
                    for (q,others) in &teams {
                        if q!=c && others.contains(&x) { missing=c^q; }
                    }
                }
                let (ask,reply)=if missing==0 {(0,0)} else {
                    let low=missing.trailing_zeros();
                    let other=*rows.iter().find(|&&r|r!=x).unwrap();
                    (low+1,(other>>low)&1)
                };
                writeln!(out,"{u} {c} {x} {n} {rank} {spot} {tag} {ask} {reply}").unwrap();
            }
        }
    }
    out.flush().unwrap();
}

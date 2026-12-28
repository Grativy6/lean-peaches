//! Small, offline reader for the twelve-place survey.
//! Input consists of 52 winning masks, 31 losing supersets and 31 private designs.
//! X1 is the low bit. All four y labels are implicit.
use std::io::{self, Read, Write};

fn invalid() -> ! {
    eprintln!("invalid or inconsistent sunflower inventory");
    std::process::exit(2)
}
fn subset(a:u16,b:u16)->bool {a&b==a}
fn clean(a:&[u16], weight:Option<u32>)->bool {
    a.iter().enumerate().all(|(i,&m)| m<2048 && !a[..i].contains(&m)
        && weight.is_none_or(|k| m.count_ones()==k))
}
fn main(){
    let mut text=String::new();
    if io::stdin().take(1001).read_to_string(&mut text).is_err()||text.len()>1000 {invalid()}
    let mut masks=Vec::<u16>::new();
    for word in text.split_whitespace() {
        if !word.bytes().all(|b|b.is_ascii_digit()){invalid()}
        masks.push(word.parse().unwrap_or_else(|_|invalid()))
    }
    if masks.len()!=114 {invalid()}
    let (wins,more)=masks.split_at(52);
    let (maximal,private)=more.split_at(31);
    if !clean(wins,Some(5))||!clean(maximal,None)||!clean(private,Some(5)){invalid()}
    for (i,&m) in private.iter().enumerate() {
        if !subset(m,maximal[i])||maximal.iter().filter(|&&s|subset(m,s)).count()!=1 {invalid()}
        for &a in &private[..i] {
            if !wins.iter().any(|&w|subset(w,m|a)){invalid()}
        }
    }
    let mut rows=String::new();
    for s in 0u16..2048 {
        let w=wins.iter().position(|&m|subset(m,s));
        let a=maximal.iter().position(|&m|subset(s,m));
        let signed=match (w,a) {
            (Some(j),None)=>j as i32+1,
            (None,Some(j))=>-(j as i32+1),
            _=>invalid()
        };
        rows.push_str(&format!("{s} {signed}\n"));
    }
    io::stdout().lock().write_all(rows.as_bytes()).unwrap()
}

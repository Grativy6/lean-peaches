//! Working-copy deletion orders. A 1 is a mismatch with the invoice.
//! No file IO. Use one request per line.
use std::io::{self,BufRead};
use std::fmt::Write;

fn num(s:&str)->Option<usize>{
    let x=s.parse::<usize>().ok()?;
    (s==x.to_string()).then_some(x)
}

// Evaluate every permitted test, including the empty one.
fn scan(t:usize,k:usize,rows:&[usize],order:&[usize])->String{
    let mut tests:Vec<(usize,usize)>=(0..1usize<<t)
        .filter(|v|v.count_ones() as usize<=k)
        .map(|v|(v,rows.iter().filter(|&&q|q&v==0).count())).collect();
    tests.sort_unstable_by_key(|&(v,_)|(v.count_ones(),v));
    let mut kept=vec![true;rows.len()];
    for &i in order {
        if tests.iter().any(|&(v,n)|n==1 && rows[i]&v==0){continue}
        kept[i]=false;
        for (v,n) in &mut tests {
            if rows[i]&*v==0{*n-=1}
        }
    }
    let mut out=String::from("keep");
    for (i,&q) in rows.iter().enumerate(){
        if !kept[i]{continue}
        let v=tests.iter().find(|&&(v,n)|n==1&&q&v==0).expect("permanent witness").0;
        write!(&mut out," {}:{}",i+1,v).unwrap()
    }
    out
}

// Accumulate exact counts over all permutations. Each state knows which
// rows are untested and which were removed. All other rows are locked.
fn all(t:usize,k:usize,rows:&[usize])->String{
    let width=1usize<<rows.len();
    let full=width-1;
    let mut accepts=vec![true;width];
    for v in 0..1usize<<t {
        if v.count_ones() as usize>k{continue}
        let mut good=0;
        for (j,&q) in rows.iter().enumerate(){
            if q&v==0{good|=1<<j}
        }
        if good!=0{accepts[full^good]=false}
    }
    // Every subset of a failing proposal also fails.
    for s in (1..width).rev(){
        if accepts[s]{continue}
        let mut bits=s;
        while bits!=0 {
            let bit=bits&bits.wrapping_neg();
            accepts[s^bit]=false;
            bits^=bit
        }
    }
    let mut paths=vec![0u64;width*width];
    paths[full*width]=1;
    for p in (1..width).rev(){
        let mut d=full^p;
        loop {
            let w=paths[p*width+d];
            if w>0 {
                let mut choices=p;
                while choices!=0 {
                    let b=choices&choices.wrapping_neg();
                    let next=if accepts[full^d^b]{d|b}else{d};
                    paths[(p^b)*width+next]+=w;
                    choices^=b;
                }
            }
            if d==0{break}
            d=(d-1)&(full^p)
        }
    }
    let mut out=String::from("orders");
    for s in 0..width{
        let number=paths[full^s];
        if number>0 {write!(&mut out," {s}:{number}").unwrap()}
    }
    out
}

fn run(line:&str)->Option<String>{
    let mut a=line.split_ascii_whitespace();
    let mode=a.next()?;
    let t=num(a.next()?)?;
    let k=num(a.next()?)?;
    if t>17||k>17{return None}
    let schedule=if mode=="run"{Some(a.next()?)}else if mode=="all"{None}else{return None};
    let mut rows=vec![];
    for word in a{
        if rows.len()>=160{return None}
        let mut mask=0;
        if t==0 {if word!="-"{return None}}
        else {
            if word.len()!=t{return None}
            for (x,c) in word.bytes().enumerate(){
                match c {b'0'=>(),b'1'=>mask|=1<<x,_=>return None}
            }
        }
        rows.push(mask)
    }
    if let Some(s)=schedule {
        let mut order=vec![];
        if s!="-" {
            for word in s.split(','){
                let i=num(word)?.checked_sub(1)?;
                if i>=rows.len()||order.contains(&i){return None}
                order.push(i)
            }
        }
        if order.len()!=rows.len(){return None}
        Some(scan(t,k,&rows,&order))
    }else if rows.len()<=10 {Some(all(t,k,&rows))} else {None}
}
fn main(){
    for line in io::stdin().lock().lines(){
        println!("{}",run(&line.unwrap()).as_deref().unwrap_or("invalid"));
    }
}

//! Per original, retain only visible disagreements on lines the original
//! supports and add one group-test column. Try all projected views.
//! One-based IDs, zero-based bit masks, lowest bit for the first line.
use std::io::{self,BufRead};

fn num(x:&str)->Option<usize>{
    let n=x.parse::<usize>().ok()?;
    if x!=n.to_string(){return None}
    Some(n)
}

fn audit(line:&str)->Option<String>{
    let mut words=line.split_ascii_whitespace();
    let t=num(words.next()?)?;
    if t>16{return None}
    let keep=words.next()?;
    let mut rows=vec![];
    for token in words {
        let (raw,data)=token.split_once(':')?;
        let g=num(raw)?;
        if rows.len()>=64 || !(1..=64).contains(&g){return None}
        let mut missing=0usize;
        if t==0 {
            if data!="-" {return None}
        }else{
            if data.len()!=t {return None}
            for (x,b) in data.bytes().enumerate(){
                match b {b'0'=>(),b'1'=>missing|=1<<x,_=>return None}
            }
        }
        rows.push((g,missing));
    }
    let mut selected=vec![];
    if keep!="-" {
        for token in keep.split(','){
            let id=num(token)?.checked_sub(1)?;
            if id>=rows.len() || selected.contains(&id){return None}
            selected.push(id);
        }
    }
    let mut out=vec![];
    let mut price=t+2;
    let mut lost=None;
    for (i,&(g,x)) in rows.iter().enumerate(){
        let projected:Vec<usize>=selected.iter().map(|&j|{
            let (p,y)=rows[j];(y & !x) | (usize::from(g!=p)<<t)
        }).collect();
        if let Some(k)=projected.iter().position(|&b|b==0){
            out.push(format!("by{}",selected[k]+1));
            continue
        }
        let mut top=(t+2,0usize);
        for mask in 0usize..(1<<(t+1)){
            let cost=mask.count_ones() as usize;
            if cost<top.0 && projected.iter().all(|v|v&mask!=0){top=(cost,mask)}
        }
        out.push(format!("{}:{}",top.0,top.1));
        if top.0<price{price=top.0;lost=Some((i+1,top.1))}
    }
    let head=match lost{
        Some((i,mask))=>format!("loss {price} {i} {mask}"),
        None=>"stable".into()
    };
    Some(format!("{head} | {}",out.join(" ")))
}

fn main()->io::Result<()>{
    for line in io::stdin().lock().lines(){
        println!("{}",audit(&line?).unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}

//! A working copy must preserve whether any quote matches, including
//! future comparisons consistent with the supplied group labels.
//! The source records are never edited. Positions are one-based on the wire.
use std::io::{self,BufRead};

#[derive(Clone,Copy)]
struct Quote { group:usize, miss:u32 }

fn number(s:&str)->Option<usize>{
    let n=s.parse::<usize>().ok()?;
    if n.to_string()==s { Some(n) } else { None }
}
fn ids(xs:&[usize])->String{
    if xs.is_empty() {return "-".into()}
    xs.iter().map(|x|(x+1).to_string()).collect::<Vec<_>>().join(",")
}
fn run(line:&str)->Option<String>{
    let mut tokens=line.split_ascii_whitespace();
    let t=number(tokens.next()?)?;
    if t>17{return None}
    let retain=tokens.next()?;
    let mut rows=vec![];
    for token in tokens{
        if rows.len()>=64 {return None}
        let (g,word)=token.split_once(':')?;
        let group=number(g)?;
        if !(1..=64).contains(&group){return None}
        let mut miss=0;
        if t==0{
            if word!="-" {return None}
        }else{
            if word.len()!=t {return None}
            for (i,b) in word.bytes().enumerate(){
                match b { b'1'=>miss|=1<<i,b'0'=>(),_=>return None }
            }
        }
        rows.push(Quote{group,miss});
    }
    let serves=|i:usize,j:usize| rows[i].group==rows[j].group && rows[j].miss & !rows[i].miss==0;
    let m=rows.len();
    // Keep the earliest member of each best agreement pattern in each group.
    let core:Vec<_>=(0..m).filter(|&i| !(0..m).any(|j| serves(i,j) &&
                          (rows[j].miss!=rows[i].miss || j<i))).collect();
    let mapping:Vec<_>=(0..m).map(|i|core.iter().copied().find(|&j|serves(i,j))).collect::<Option<_>>()?;
    let mut requested=Vec::new();
    match retain{
        "best"=>requested=core.clone(),
        "-"=>(),
        list=>for raw in list.split(','){
            let j=number(raw)?.checked_sub(1)?;
            if j>=m || requested.contains(&j){return None}
            requested.push(j);
        }
    }
    let first=(0..m).find(|&i|!requested.iter().any(|&j|serves(i,j)));
    let verdict=if let Some(i)=first{
        let visible=((1u32<<t)-1)^rows[i].miss;
        format!("gap {} {} {}",i+1,visible,rows[i].group)
    }else if requested.len()==core.len(){
        "smallest".to_string()
    }else{"extra".to_string()};
    Some(format!("{} {} {verdict}",ids(&core),ids(&mapping)))
}

fn main()->io::Result<()>{
    for raw in io::stdin().lock().lines(){
        println!("{}",run(&raw?).unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}

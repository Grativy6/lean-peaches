//! Synthetic orders. Wires use rates 7..1 followed by the optional check.
//! Return 0 for manual review, 1..8 for the matching valid order in price enumeration.
use std::io::{self,BufRead};
type Answer<T> = Result<T,&'static str>;
fn word(s:&str,n:usize)->Answer<u16>{
    if s.len()!=n || !s.bytes().all(|b| b==b'0'||b==b'1'){return Err("syntax");}
    u16::from_str_radix(s,2).map_err(|_|"syntax")
}
fn choices()->Vec<u16>{
    (0..128u16).filter(|x|(0..7).map(|i|(1+i)*(1+((x>>i)&1))).sum::<u16>()==42).collect()
}
fn check(x:u16)->u16{(x<<1)+((x&0b0110100).count_ones()%2) as u16}
fn gap(x:u16,y:u16)->u32{(x^y).count_ones()}
fn width(mode:&str)->Answer<usize>{
    match mode{"before"=>Ok(8),"plain"|"after"=>Ok(7),_=>Err("mode")}
}
fn assess(mode:&str,x:u16,orders:&[u16])->(u16,u16,Vec<u32>,Vec<u32>){
    let z=if mode=="after"{check(x)}else{x};
    let mut answer=0;
    let mut wire=Vec::new();
    let mut used=Vec::new();
    for (i,&y) in orders.iter().enumerate(){
        wire.push(gap(x,if mode=="before"{check(y)}else{y}));
        let d=gap(z,if mode=="plain"{y}else{check(y)});
        used.push(d);
        if d<=1{
            assert_eq!(answer,0);
            answer=i as u16+1;
        }
    }
    (answer,z,wire,used)
}
fn digits(x:&[u32])->String{x.iter().map(|d|char::from_digit(*d,10).unwrap()).collect()}
fn inspect(mode:&str,s:&str,orders:&[u16])->Answer<String>{
    let n=width(mode)?;
    let x=word(s,n)?;
    let (ans,z,wire,used)=assess(mode,x,orders);
    let m=if mode=="plain"{7}else{8};
    Ok(format!("{ans} {z:0m$b} {} {}",digits(&wire),digits(&used)))
}
fn extend(s:&str,orders:&[u16])->Answer<String>{
    let b=word(s,8)?;
    let table:Vec<_>=orders.iter().enumerate().map(|(i,x)|(x<<1)+((b>>(7-i))&1)).collect();
    let mut d=9;
    for (i,&a) in table.iter().enumerate(){for &other in &table[..i]{d=d.min(gap(a,other));}}
    let mut fail=0;
    for &a in &table {
        for u in 0..8{for v in 0..u{
            let y=a^(1<<u)^(1<<v);
            if table.iter().any(|&t|gap(y,t)<=1){fail+=1;}
        }}
    }
    Ok(format!("{d} {fail}"))
}
fn sweep(mode:&str,s:&str,orders:&[u16])->Answer<String>{
    let n=width(mode)?;
    let i=match s.as_bytes(){[x @ b'A'..=b'H']=>usize::from(*x-b'A'),_=>return Err("row")};
    let clean=if n==8{check(orders[i])}else{orders[i]};
    let mut totals=vec![[0,0,0];n+1];
    for mask in 0..(1u16<<n){
        let got=assess(mode,clean^mask,orders).0 as usize;
        let bucket=if got==i+1{0}else if got==0{1}else{2};
        totals[mask.count_ones() as usize][bucket]+=1;
    }
    Ok(totals.iter().map(|[a,b,c]|format!("{a},{b},{c}")).collect::<Vec<_>>().join(" "))
}
fn list(v:&[u32])->String{v.iter().map(|x|x.to_string()).collect::<Vec<_>>().join(",")}
fn drops(s:&str)->Answer<String>{
    let all=s.split(',').collect::<Vec<_>>();
    let n=all[0].len();
    if !(4..=12).contains(&n)||!(2..=16).contains(&all.len()){return Err("size");}
    let r=all.iter().map(|q|word(q,n)).collect::<Answer<Vec<_>>>()?;
    let mut d=13;
    for (i,&a) in r.iter().enumerate(){for &b in &r[..i]{d=d.min(gap(a,b));}}
    if d<4{return Err("distance");}
    let mut before=vec![0;r.len()];
    let mut lost=vec![vec![0;n];r.len()];
    for (i,&x) in r.iter().enumerate(){
        for &y in &r{
            if gap(x,y)==d{
                before[i]+=d;
                for p in 0..n{if (x^y) & (1<<(n-1-p))!=0{lost[i][p]+=d-1;}}
            }
        }
        assert_eq!(lost[i].iter().sum::<u32>(),(d-1)*before[i]);
    }
    Ok(format!("{d} {} {}",list(&before),lost.iter().map(|r|list(r)).collect::<Vec<_>>().join(" ")))
}
fn run(line:&str)->Answer<String>{
    if line.len()>256 || !line.is_ascii(){return Err("syntax");}
    let r=choices();
    match line.split(' ').collect::<Vec<_>>().as_slice(){
        ["read",mode,data]=>inspect(mode,data,&r),
        ["walk",mode,row]=>sweep(mode,row,&r),
        ["extend",data]=>extend(data,&r),
        ["drops",data]=>drops(data),
        _=>Err("syntax")
    }
}
fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut line = Vec::with_capacity(256);
    loop {
        line.clear();
        let (mut got,mut overflow) = (false,false);
        loop {
            let buf = input.fill_buf()?;
            if buf.is_empty() { break; }
            got = true;
            let end = buf.iter().position(|b| *b == b'\n');
            let n = end.unwrap_or(buf.len());
            if line.len()+n > 257 { overflow=true; }
            if !overflow { line.extend_from_slice(&buf[..n]); }
            input.consume(n+usize::from(end.is_some()));
            if end.is_some() { break; }
        }
        if !got { break; }
        if line.last()==Some(&b'\r') { line.pop(); }
        let input = std::str::from_utf8(&line).ok().filter(|_| !overflow);
        match input.ok_or("syntax").and_then(run) {
            Ok(answer) => println!("{answer}"),
            Err(reason) => println!("{reason}"),
        }
    }
    Ok(())
}

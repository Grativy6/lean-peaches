//! Directly count answer groups. The caller provides eight 7-bit words.
//! Text positions read from 7 down to 1. Sort the words independently of input order.
use std::io::{self,BufRead};
type Answer<T> = Result<T,&'static str>;
type Rows=[u8;8];

fn parse(s:&str)->Answer<Rows>{
    let mut out=[0;8];
    let words:Vec<_>=s.split(',').collect();
    if words.len()!=8 {return Err("shape");}
    for (x,p) in out.iter_mut().zip(words){
        if p.len()!=7 || !p.bytes().all(|b| b==b'0'||b==b'1'){return Err("syntax");}
        *x=u8::from_str_radix(p,2).map_err(|_|"syntax")?;
    }
    out.sort_unstable();
    if out.windows(2).any(|w| w[0]==w[1]){return Err("repeated");}
    Ok(out)
}
fn bit(x:u8,k:u8)->u8{(x>>(k-1))&1}
fn column(r:&Rows,k:u8)->u8{
    r[..4].iter().fold(0,|u,&x|2*u+bit(x,k))
}
fn pair(r:&Rows,i:u8,j:u8)->[u8;4]{
    let mut t=[0;4];
    for &x in r{t[(2*bit(x,i)+bit(x,j)) as usize]+=1;}
    t
}
fn groups(r:&Rows,i:u8,j:u8,k:u8)->[u8;8]{
    let mut g=[0;8];
    for &x in r{g[(4*bit(x,i)+2*bit(x,j)+bit(x,k)) as usize]+=1;}
    g
}
fn csv(v:&[String])->String{if v.is_empty(){"-".into()}else{v.join(",")}}
fn summarize(r:&Rows)->Answer<String>{
    let mut edges=Vec::new();
    let mut faces=Vec::new();
    let mut ok=true;
    for i in 1..=7{
        for j in (i+1)..=7{
            let seen=pair(r,i,j);
            ok&=!seen.contains(&0);
            if seen==[2;4]{edges.push(format!("{i}{j}"));}
            for k in (j+1)..=7{
                if groups(r,i,j,k)==[1;8]{faces.push(format!("{i}{j}{k}"));}
            }
        }
    }
    let anti=(0..4).all(|i|r[i]^r[7-i]==127);
    let graph=format!("{} {}",csv(&edges),csv(&faces));
    if !anti || !ok{return Ok(format!("outside {} {} {graph}",u8::from(anti),u8::from(ok)));}
    let cols:Vec<_>=(1..=7).rev().map(|i|column(r,i)).collect();
    let keys:Vec<_>=cols.iter().map(|x|(*x).min(15-*x)).collect();
    let hole=(0u8..8).find(|z|!keys.contains(z)).ok_or("arithmetic")?;
    let small:Vec<u8>=(1..=7).filter(|i| keys[(7-i) as usize].count_ones()%2==hole.count_ones()%2).collect();
    if small.len()!=3 || edges.len()!=9 || faces.len()!=5{return Err("arithmetic");}
    let extra:Vec<u8>=r.iter().map(|&x|small.iter().fold(0,|acc,&i|acc^bit(x,i))).collect();
    let mut distances=[0usize;9];let mut corrected=[0usize;9];
    for i in 0..8{for j in 0..i{
        let n=(r[i]^r[j]).count_ones() as usize;
        distances[n]+=1;corrected[n+(extra[i]^extra[j]) as usize]+=1;
    }}
    if corrected[4]!=24 || corrected[8]!=4{return Err("arithmetic");}
    let bits:String=extra.into_iter().map(|x|(b'0'+x) as char).collect();
    let head=csv(&cols.iter().map(|x|x.to_string()).collect::<Vec<_>>());
    let s:String=small.into_iter().map(|i|(b'0'+i) as char).collect();
    Ok(format!("fits {head} {hole} {s} {bits} {graph} {},{},{} {},{}",
        distances[3],distances[4],distances[7],corrected[4],corrected[8]))
}
fn run(line:&str)->Answer<String>{
    if line.len()>256 || !line.is_ascii(){return Err("syntax");}
    match line.split(' ').collect::<Vec<_>>().as_slice(){
        ["audit",data]=>summarize(&parse(data)?),
        ["read",data,q]=>{
            let rows=parse(data)?;
            if q.len()!=3 || !q.bytes().all(|v|(b'1'..=b'7').contains(&v)){return Err("query");}
            let v=q.as_bytes();let (i,j,k)=(v[0]-48,v[1]-48,v[2]-48);
            if i==j||i==k||j==k{return Err("query");}
            let g=groups(&rows,i,j,k);
            Ok(g.iter().map(|x|(b'0'+x) as char).collect())
        }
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

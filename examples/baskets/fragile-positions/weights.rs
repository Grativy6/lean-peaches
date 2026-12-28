//! Exact audit of the 42-unit invoice with two changed positions.
//! Every reader sees only the delivered word. Wire order is 7..1,K; K has number 0.
use std::io::{self,BufRead};
type Answer<T> = Result<T,&'static str>;
const SHORT:[&str;6]=["-","1","2","4","12","47"];
const FIXED:[&str;3]=["12","14","124"];
fn choices()->Vec<u16>{
    (0..128u16).filter(|x|(0..7).map(|i|(1+i)*(1+((x>>i)&1))).sum::<u16>()==42).collect()
}
fn check(x:u16)->u16{(x<<1)+((x&0b0110100).count_ones()%2) as u16}
fn gap(x:u16,y:u16)->u32{(x^y).count_ones()}

fn xor_group(x:u16)->u16{(0..8).filter(|&i|x&(1<<i)!=0).fold(0,|v,i|v^i)}
fn label(a:u16,b:u16)->String{format!("{a}{}",if b==0{'K'}else{char::from_digit(b.into(),10).unwrap()})}
fn pairs()->Vec<(String,u16)>{
    let mut items=Vec::new();
    for g in 1u16..8{
        for a in (1..8).rev(){
            let b=a^g;
            if a>b{items.push((label(a,b),(1<<a)|(1<<b)))}
        }
    }
    items
}
fn splits(p:&[usize],r:&[u16],q:&str)->bool{
    let m=q.bytes().fold(0u16,|v,b|if b==b'-'{0}else{v|(1<<(b-b'0'))});
    p.iter().enumerate().all(|(i,&a)|p[..i].iter().all(|&b|(r[a]^r[b])&m!=0))
}
fn reply(x:u16,q:&str)->String{
    if q=="-"{return q.to_string()}
    q.bytes().map(|c|if x&(1<<(c-b'0'))!=0{'1'}else{'0'}).collect()
}
struct Plan{
    wire:u16,
    group:u16,
    candidates:String,
    brief:usize,
    universal:usize,
}
fn read(r:&[u16],wire:u16)->Answer<Plan>{
    let p:Vec<_>=(0..r.len()).filter(|&j|gap(r[j],wire)<=2).collect();
    if p.is_empty()||gap(wire,r[p[0]])!=2{return Err("outside")}
    let ok=|q|splits(&p,r,q);
    let brief=match p.len(){
        1=>0,
        2 if ok("1") && !ok("4")=>1,
        2 if ok("2") && !ok("1")=>2,
        2=>3,
        3 if ok("12")=>4,
        3=>5,
        _=>return Err("outside")
    };
    let group=xor_group(wire);
    let universal=match group{3=>1,5|6=>0,1|2|4|7=>2,_=>return Err("outside")};
    assert!(ok(SHORT[brief]) && ok(FIXED[universal]));
    let candidates=p.iter().map(|&i|(b'A'+i as u8) as char).collect();
    Ok(Plan{wire,group,candidates,brief,universal})
}
fn amount(q:&str)->u128{if q=="-"{0}else{q.len() as u128}}
fn csv(x:&[u128])->String{x.iter().map(u128::to_string).collect::<Vec<_>>().join(",")}
fn parse(t:&str)->Answer<Vec<u128>>{
    let items=t.split(',').collect::<Vec<_>>();
    if items.len()!=28{return Err("count")}
    let mut out=Vec::new();
    for x in items{
        if x.len()>20||x.is_empty()||!x.bytes().all(|b|b.is_ascii_digit())||
           (x.len()>1&&x.starts_with('0')){return Err("number")}
        out.push(u128::from(x.parse::<u64>().map_err(|_|"number")?))
    }
    if out.iter().all(|&x|x==0){return Err("empty")}
    Ok(out)
}
fn weigh(r:&[u16],events:&[(String,u16)],w:&[u128])->Answer<String>{
    let mut visible=[[0u128;6];8];
    let mut budget=[0u128;8];
    let mut fixed=[0u128;3];
    for (j,(_,m)) in events.iter().enumerate(){
        for (i,x) in r.iter().enumerate(){
            let a=read(r,x^m)?;
            visible[i][a.brief]+=w[j];
            budget[i]+=w[j]*amount(SHORT[a.brief]);
            if i==0{fixed[a.universal]+=w[j]}
            assert_eq!(a.group,xor_group(*m));
        }
    }
    let cost=fixed[0]*2+fixed[1]*2+fixed[2]*3;
    let same=visible.iter().all(|v|*v==visible[0]);
    Ok(format!("{} {} {} {} {} {}",w.iter().sum::<u128>(),cost,
        if same{"same"}else{"different"},csv(&fixed),csv(&budget),
        visible.iter().map(|t|csv(t)).collect::<Vec<_>>().join(" ")))
}
fn run(r:&[u16],events:&[(String,u16)],line:&str)->Answer<String>{
    if line.len()>600 || !line.is_ascii(){return Err("syntax")}
    match line.split(' ').collect::<Vec<_>>().as_slice(){
        ["read",s]=>{
            if s.len()!=8||!s.bytes().all(|v|v==b'0'||v==b'1'){return Err("syntax")}
            let a=read(r,u16::from_str_radix(s,2).map_err(|_|"syntax")?)?;
            Ok(format!("{} {} {} {}",a.group,a.candidates,SHORT[a.brief],FIXED[a.universal]))
        },
        ["event",pair,who]=>{
            let (e,(_,m))=events.iter().enumerate().find(|(_,t)|t.0==*pair).ok_or("pair")?;
            let i=match who.as_bytes(){[c @ b'A'..=b'H']=>usize::from(*c-b'A'),_=>return Err("order")};
            let a=read(r,r[i]^m)?;
            let b=SHORT[a.brief];let d=FIXED[a.universal];
            Ok(format!("{} {:08b} {} {} {} {} {} {}",e,a.wire,a.group,a.candidates,
               b,reply(r[i],b),d,reply(r[i],d)))
        },
        ["weigh",s]=>weigh(r,events,&parse(s)?),
        _=>Err("syntax")
    }
}
fn main() -> io::Result<()> {
    let r=choices().into_iter().map(check).collect::<Vec<_>>();
    let ps=pairs();
    let mut input = io::stdin().lock();
    let mut line = Vec::with_capacity(600);
    loop {
        line.clear();
        let (mut got,mut overflow) = (false,false);
        loop {
            let buf = input.fill_buf()?;
            if buf.is_empty() { break; }
            got = true;
            let end = buf.iter().position(|b| *b == b'\n');
            let n = end.unwrap_or(buf.len());
            if line.len()+n > 601 { overflow=true; }
            if !overflow { line.extend_from_slice(&buf[..n]); }
            input.consume(n+usize::from(end.is_some()));
            if end.is_some() { break; }
        }
        if !got { break; }
        if line.last()==Some(&b'\r') { line.pop(); }
        let input = std::str::from_utf8(&line).ok().filter(|_| !overflow);
        match input.ok_or("syntax").and_then(|q|run(&r,&ps,q)) {
            Ok(answer) => println!("{answer}"),
            Err(reason) => println!("{reason}"),
        }
    }
    Ok(())
}

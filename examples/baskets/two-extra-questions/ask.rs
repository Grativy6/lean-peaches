//! Optimal confirmations with weight two on the pair 76 and one everywhere else.
//! Every reader sees only the delivered word. Wire order is 7..1,K; K has number 0.
use std::io::{self,BufRead};
type Answer<T> = Result<T,&'static str>;
const SHORT:[&str;6]=["-","1","2","4","12","47"];
const OPT:[&str;7]=["-","1","2","4","12","17","27"];
fn choices()->Vec<u16>{
    (0..128u16).filter(|x|(0..7).map(|i|(1+i)*(1+((x>>i)&1))).sum::<u16>()==42).collect()
}
fn check(x:u16)->u16{(x<<1)+((x&0b0110100).count_ones()%2) as u16}
fn gap(x:u16,y:u16)->u32{(x^y).count_ones()}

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
    candidates:String,
    brief:usize,
    choice:usize,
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
    let candidates:String=p.iter().map(|&i|(b'A'+i as u8) as char).collect();
    // The decision sees only the delivery. The event command adds the witness later.
    let choice=match p.len(){
        1 if wire==0b00001100 || wire==0b11110011 => 6,
        1 => 0,
        2 => brief,
        3 if candidates=="ABE" || candidates=="DGH" => 5,
        3 if ok("27") => 6,
        3 if ok("17") => 5,
        3 => 4,
        _=>return Err("outside"),
    };
    assert!(ok(SHORT[brief]) && ok(OPT[choice]));
    Ok(Plan{wire,candidates,brief,choice})
}
fn price(m:&str)->usize{if m=="-"{0}else{m.len()}}
fn weight(j:usize)->usize{if j==0{2}else{1}}
fn ledger(r:&[u16],events:&[(String,u16)],i:usize)->Answer<String>{
    let (mut counts,mut bill,mut weighted)=([0;7],0,0);
    for (j,(_,m)) in events.iter().enumerate(){
        let plan=read(r,r[i]^m)?;
        let n=price(OPT[plan.choice]);
        bill+=n;
        weighted+=weight(j)*n;
        counts[plan.choice]+=weight(j);
    }
    Ok(format!("{bill} {weighted} {}",counts.iter().map(usize::to_string).collect::<Vec<_>>().join(",")))
}
fn sender(s:&str)->Answer<usize>{
    match s.as_bytes(){[x @ b'A'..=b'H']=>Ok(usize::from(*x-b'A')),_=>Err("order")}
}
fn run(r:&[u16],events:&[(String,u16)],line:&str)->Answer<String>{
    if line.len()>160||!line.is_ascii(){return Err("syntax")}
    match line.split(' ').collect::<Vec<_>>().as_slice(){
        ["read",s]=>{
            if s.len()!=8||!s.bytes().all(|b|b==b'0'||b==b'1'){return Err("syntax")}
            let a=read(r,u16::from_str_radix(s,2).map_err(|_|"syntax")?)?;
            Ok(format!("{} {} {}",a.candidates,SHORT[a.brief],OPT[a.choice]))
        }
        ["bill",who]=>ledger(r,events,sender(who)?),
        ["event",pair,who]=>{
            let (e,(_,m))=events.iter().enumerate().find(|(_,t)|t.0==*pair).ok_or("pair")?;
            let i=sender(who)?;
            let a=read(r,r[i]^m)?;
            let b=SHORT[a.brief];let d=OPT[a.choice];
            Ok(format!("{} {:08b} {} {} {} {} {} {}",e,a.wire,weight(e),a.candidates,
               b,reply(r[i],b),d,reply(r[i],d)))
        }
        _=>Err("syntax")
    }
}
fn main() -> io::Result<()> {
    let r=choices().into_iter().map(check).collect::<Vec<_>>();
    let ps=pairs();
    let mut input = io::stdin().lock();
    let mut line = Vec::with_capacity(160);
    loop {
        line.clear();
        let (mut got,mut overflow) = (false,false);
        loop {
            let buf = input.fill_buf()?;
            if buf.is_empty() { break; }
            got = true;
            let end = buf.iter().position(|b| *b == b'\n');
            let n = end.unwrap_or(buf.len());
            if line.len()+n > 161 { overflow=true; }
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

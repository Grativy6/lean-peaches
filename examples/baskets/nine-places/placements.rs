//! One representative policy per length placement. Only the delivered bits reach the clerk.
use std::io::{self,BufRead};
type Answer<T> = Result<T,&'static str>;
const MAX:usize=856_073;
const Q:[&str;10]=["-","1","2","4","12","17","27","47","24","14"];
const FEE:[usize;10]=[0,1,1,1,2,2,2,2,2,2];
type Map=[u8;256];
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

fn candidate_set(r:&[u16],wire:u16)->Vec<usize>{
    (0..8).filter(|&i|gap(r[i],wire)==2).collect()
}
fn names(p:&[usize])->String{p.iter().map(|&i|(b'A'+i as u8) as char).collect()}
fn prepare(r:&[u16],wire:u16,panel:u8)->u8{
    let p=candidate_set(r,wire);
    let ok=|q|splits(&p,r,q);
    let code=names(&p);
    match p.len(){
        0|1=>0,
        2 if ok("1") && !ok("4")=>1,
        2 if ok("2") && !ok("1")=>2,
        2=>3,
        3 if panel==6=>{
            if code=="ABE"||code=="DGH"{5}else if ok("27"){6}else if ok("17"){5}else{4}
        }
        3 if panel==5=>match code.as_str(){
            "ABE"|"ACE"|"ACG"|"AEF"|"AEG"|"BDF"|"BDH"|"BEF"|"BFH"|"CDG"|"CDH"|"CEG"|"DFH"|"DGH"=>5,
            "ABC"|"ADF"|"ADG"|"AFG"|"BCE"|"BCH"|"BEH"|"CEH"|"DFG"|"FGH"=>8,
            _=>4
        }
        3 if panel==7=>match code.as_str(){
            "ACG"|"ADF"|"ADG"|"AEG"|"AFG"|"BCE"|"BCH"|"BDF"|"BDH"|"BEH"|"BFH"|"CEG"|"CEH"|"DFG"=>7,
            "ABE"|"ABF"|"ACD"|"AEF"|"BEF"|"CDG"|"CDH"|"CGH"|"DGH"|"EFH"=>4,
            _=>9
        }
        _=>unreachable!()
    }
}
fn matchings(wires:&[(u8,u16)],start:usize,taken:u16,now:&mut Vec<u8>,out:&mut Vec<Vec<u8>>){
    out.push(now.clone());
    for i in start..wires.len(){
        let (w,v)=wires[i];
        if v&taken==0{
            now.push(w);
            matchings(wires,i+1,taken|v,now,out);
            now.pop();
        }
    }
}
struct Desk{
    r:Vec<u16>,
    ps:Vec<(String,u16)>,
    singleton:[[usize;4];8],
    ways:Vec<Vec<u8>>,
    permitted:[[bool;10];256],
    baseline:[Map;3],
    markers:[u128;256],
}
impl Desk{
    fn new()->Self{
        let r:Vec<_>=choices().into_iter().map(check).collect();
        let ps=pairs();
        let mut permitted=[[false;10];256];
        let mut baseline=[[0;256];3];
        let mut edges=Vec::new();
        let mut singleton=[[0;4];8];
        let mut markers=[0;256];
        let mut held=0;
        for i in 0..256{
            let p=candidate_set(&r,i as u16);
            if p.is_empty(){continue}
            markers[i]=1u128<<held;
            held+=1;
            if p.len()==2 && !p.contains(&0) && !p.contains(&7){
                edges.push((i as u8,(1<<p[0])|(1<<p[1])));
            }
            for (k,&q) in Q.iter().enumerate(){permitted[i][k]=splits(&p,&r,q)}
            for (k,panel) in [6,5,7].into_iter().enumerate(){
                let q=prepare(&r,i as u16,panel);
                assert!(permitted[i][q as usize]);
                assert_eq!(FEE[q as usize],p.len()-1);
                baseline[k][i]=q;
            }
        }
        for i in 0..8{
            let hits:Vec<_>=ps.iter().map(|(_,m)|(r[i]^m) as usize)
                .filter(|&w|candidate_set(&r,w as u16).len()==1).collect();
            singleton[i]=hits.try_into().unwrap();
        }
        let mut ways=Vec::new();
        matchings(&edges,0,0,&mut Vec::new(),&mut ways);
        ways.sort_by(|a,b|a.len().cmp(&b.len()).then(a.cmp(b)));
        assert_eq!((held,ways.len(),edges.len()),(112,209,24));
        Self{r,ps,singleton,ways,permitted,baseline,markers}
    }
    fn shape(&self,n:usize)->Map{
        if n<10{
            let mut p=self.baseline[0];
            p[self.singleton[0][1+(n-1)/3]]=6;
            p[self.singleton[7][1+(n-1)%3]]=6;
            return p
        }
        let matching=&self.ways[(n-10)/4096];
        let (k,q)=[6u8,5,7].into_iter().enumerate()
            .find(|&(_,q)|matching.iter().all(|&w|self.permitted[w as usize][q as usize])).unwrap();
        let mut plan=self.baseline[k];
        let mut extra=[q;8];
        for &z in matching{
            let choice=&mut plan[z as usize];
            for i in candidate_set(&self.r,z.into()){
                extra[i]=*choice;
            }
            *choice=q;
        }
        let mut digit=(n-10)%4096;
        for i in 0..8{
            let which=if i==0||i==7{0}else{let j=digit%4;digit/=4;j};
            plan[self.singleton[i][which]]=extra[i];
        }
        plan
    }
    fn bill(&self,plan:&Map,i:usize)->(usize,usize,[u8;10]){
        let mut hist=[0;10];let(mut plain,mut weighted)=(0,0);
        for (j,(_,e)) in self.ps.iter().enumerate(){
            let w=(self.r[i]^e) as usize;
            let k=plan[w] as usize;
            assert!(self.permitted[w][k]);
            hist[k]+=1+u8::from(j==0);
            plain+=FEE[k];weighted+=FEE[k]*(1+usize::from(j==0));
        }
        (plain,weighted,hist)
    }
    fn audit(&self)->String{
        let mut signatures=Vec::with_capacity(MAX);
        let mut counts=[0;4];
        for p in &self.ways{counts[p.len()]+=1;}
        assert_eq!(counts,[1,24,120,64]);
        for n in 1..=MAX{
            let plan=self.shape(n);
            let mut sig=0u128;
            let mut first=None;
            for i in 0..8{
                let (b,w,h)=self.bill(&plan,i);
                assert_eq!(b,if n<10&&i>0&&i<7{36}else{38});
                assert_eq!(w,if n<10{38}else{40});
                assert_eq!(h,*first.get_or_insert(h));
            }
            for w in 0..256{
                let a=FEE[plan[w] as usize];
                let b=FEE[self.baseline[0][w] as usize];
                assert!(a>=b);
                if a!=b{sig|=self.markers[w];}
            }
            signatures.push(sig);
        }
        // Different supports already imply different length maps. No digest needed.
        signatures.sort_unstable();
        assert!(signatures.windows(2).all(|a|a[0]!=a[1]));
        format!("{} {} {} {} {} {} {}",counts[0],counts[1],counts[2],counts[3],self.ways.len(),signatures.len(),MAX*224)
    }
}
fn num(s:&str)->Answer<usize>{
    if s.len()>6||s.starts_with('0')||!s.bytes().all(|b|b.is_ascii_digit()){return Err("plan")}
    let n=s.parse::<usize>().map_err(|_|"plan")?;
    if !(1..=MAX).contains(&n){return Err("plan")}
    Ok(n)
}
fn sender(s:&str)->Answer<usize>{
    match s.as_bytes(){[x @ b'A'..=b'H']=>Ok(usize::from(*x-b'A')),_=>Err("order")}
}
fn run(d:&Desk,line:&str)->Answer<String>{
    if line.len()>160||!line.is_ascii(){return Err("syntax")}
    match line.split(' ').collect::<Vec<_>>().as_slice(){
        ["read",id,s]=>{
            let n=num(id)?;
            if s.len()!=8||!s.bytes().all(|b|b==b'0'||b==b'1'){return Err("syntax")}
            let z=u16::from_str_radix(s,2).map_err(|_|"syntax")?;
            let p=candidate_set(&d.r,z);
            if p.is_empty(){return Err("outside")}
            Ok(format!("{} {}",names(&p),Q[d.shape(n)[z as usize] as usize]))
        }
        ["event",id,pair,who]=>{
            let n=num(id)?;
            let (j,(_,m))=d.ps.iter().enumerate().find(|(_,k)|k.0==*pair).ok_or("pair")?;
            let i=sender(who)?;let z=d.r[i]^m;let p=candidate_set(&d.r,z);
            let q=Q[d.shape(n)[z as usize] as usize];
            Ok(format!("{j} {z:08b} {} {} {} {}",1+usize::from(j==0),names(&p),q,reply(d.r[i],q)))
        }
        ["bill",id,who]=>{
            let (b,w,h)=d.bill(&d.shape(num(id)?),sender(who)?);
            Ok(format!("{b} {w} {}",h.iter().map(u8::to_string).collect::<Vec<_>>().join(",")))
        }
        _=>Err("syntax")
    }
}
fn main() -> io::Result<()> {
    let desk=Desk::new();
    if std::env::args().nth(1).as_deref()==Some("--sweep"){
        println!("{}",desk.audit());
        return Ok(())
    }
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
        match input.ok_or("syntax").and_then(|q|run(&desk,q)) {
            Ok(answer) => println!("{answer}"),
            Err(reason) => println!("{reason}"),
        }
    }
    Ok(())
}

//! The callback. The last bit on the wire is the carried check K.
//! All observations are synthetic. Follow-up replies are assumed clean.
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
fn one(x:u16,a:u8)->u16{(x>>(a-b'1'))&1}
fn answer(x:u16,q:&str)->String{
    if q=="-"{return "-".into();}
    q.bytes().map(|a| if one(x,a)==1 {'1'} else {'0'}).collect()
}
fn tag(x:u16)->u8{
    let a=one(x,b'1');let b=one(x,b'2');let c=one(x,b'4');
    (2*(a^b)+(b^c)) as u8
}
fn valid(q:&str)->bool{
    if q=="-"{return true}
    let mut mask=0u16;
    !q.is_empty() && q.bytes().all(|a|{
        if !(b'1'..=b'7').contains(&a){return false}
        let bit=1<<(a-b'1');
        if mask & bit !=0{return false}
        mask|=bit;true
    })
}
fn pairwise<T:PartialEq>(p:&[usize],f:impl Fn(usize)->T)->bool{
    p.iter().enumerate().all(|(a,&i)|p[..a].iter().all(|&j|f(i)!=f(j)))
}
fn best(r:&[u16],p:&[usize])->String{
    if p.len()<=1{return "-".into()}
    for a in b'1'..=b'7'{if pairwise(p,|i|one(r[i],a)){return char::from(a).to_string()}}
    for a in b'1'..=b'7'{for b in a+1..=b'7'{
        if pairwise(p,|i|(one(r[i],a),one(r[i],b))){return format!("{}{}",char::from(a),char::from(b))}
    }}
    unreachable!("checked source table admits two questions")
}
fn names(p:&[usize])->String{
    if p.is_empty(){"-".into()}else{p.iter().map(|&i|(b'A'+i as u8) as char).collect()}
}
struct Desk{r:Vec<u16>,cells:Vec<Vec<usize>>,held:Vec<Vec<usize>>}
impl Desk{
    fn make()->Self{
        let r=choices();
        let cells:Vec<Vec<_>>=(0..256).map(|x|(0..r.len()).filter(|&i|gap(check(r[i]),x)<=2).collect()).collect();
        let held=cells.iter().enumerate().filter(|(x,p)|!p.is_empty()&&
            gap(check(r[p[0]]),*x as u16)==2).map(|(_,p)|p.clone()).collect();
        Self{r,cells,held}
    }
    fn view(&self,s:&str)->Answer<String>{
        let x=word(s,8)?;
        let p=&self.cells[x as usize];
        if p.is_empty(){return Ok("outside - - - -".into())}
        let surface=match gap(x,check(self.r[p[0]])){
            0=>"clean",1=>"repair",_ if p.len()==1=>"single",_=>"ask"
        };
        let q=best(&self.r,p);
        let replies=p.iter().map(|&i|answer(self.r[i],&q)).collect::<Vec<_>>().join(",");
        let labels:String=p.iter().map(|&i|(b'0'+tag(self.r[i])) as char).collect();
        Ok(format!("{surface} {} {q} {replies} {labels}",names(p)))
    }
    fn score(&self,q:&str)->Answer<String>{
        if !valid(q){return Err("query")}
        let words:Vec<_>=self.r.iter().map(|&x|answer(x,q)).collect();
        Ok(self.held.iter().filter(|s|pairwise(s,|i|&words[i])).count().to_string())
    }
    fn code(&self,z:&str)->Answer<String>{
        if z.len()!=8 || !z.bytes().all(|c|(b'0'..=b'3').contains(&c)){return Err("labels")}
        let w=z.as_bytes();
        Ok(self.held.iter().filter(|s|pairwise(s,|i|w[i])).count().to_string())
    }
    fn lookup(&self,s:&str,q:&str,a:&str)->Answer<String>{
        let x=word(s,8)?;
        if !valid(q){return Err("query")}
        if (q=="-" && a!="-")||(q!="-"&&word(a,q.len()).is_err()){return Err("answer")}
        let p:Vec<_>=self.cells[x as usize].iter().filter(|&&i|answer(self.r[i],q)==a).copied().collect();
        Ok(names(&p))
    }
}
fn run(d:&Desk,line:&str)->Answer<String>{
    if line.len()>256||!line.is_ascii(){return Err("syntax")}
    match line.split(' ').collect::<Vec<_>>().as_slice(){
        ["read",s]=>d.view(s),
        ["score",q]=>d.score(q),
        ["code",z]=>d.code(z),
        ["lookup",s,q,a]=>d.lookup(s,q,a),
        _=>Err("syntax")
    }
}
fn main() -> io::Result<()> {
    let desk=Desk::make();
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
        match input.ok_or("syntax").and_then(|q|run(&desk,q)) {
            Ok(answer) => println!("{answer}"),
            Err(reason) => println!("{reason}"),
        }
    }
    Ok(())
}

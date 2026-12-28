//! One row for each tied height pair. All orders match the proof.
//! The full-width counter, lookup, and total witness never expand the ledger.
use std::io::{self,BufRead};
type N = u128;
type Answer<T> = Result<T,&'static str>;

struct Group { c:N, d:N, len:N }
struct Sheet { groups:Vec<Group>, total:N, base:N, stop:(N,N) }

fn num(s:&str)->Answer<N>{
    if s.is_empty() || s.starts_with('0') && s.len()>1 || !s.bytes().all(|b| b.is_ascii_digit()){
        return Err("syntax");
    }
    s.parse::<N>().map_err(|_| "outside")
}
fn tri(n:N)->N{n*(n+1)/2}
fn join(xs:Vec<String>)->String{if xs.is_empty(){"-".into()}else{xs.join(";")}}

impl Sheet {
    fn new(cap:N)->Answer<Self>{
        if cap>u64::MAX as N{return Err("outside");}
        let mut blocks=Vec::new();
        let (mut total,mut base)=(0,0);
        let (mut c,mut d)=(6,8);
        while 2*c*c<=cap{
            let len=cap/(2*c*c);
            blocks.push(Group{c,d,len});
            total+=len;
            base+=tri(len);
            (c,d)=(3*c+2*d+1,4*c+3*d+1);
        }
        blocks.reverse();
        Ok(Self{groups:blocks,total,base,stop:(c,d)})
    }
    fn quote(&self)->String{
        let bits=N::BITS-self.base.leading_zeros();
        let rows=join(self.groups.iter().map(|p|
            format!("{},{},{}",p.c,p.d,p.len)).collect());
        format!("invoice {} {} {} {} {} {} {}",self.total,self.base,self.base*2,
                bits,self.stop.0,self.stop.1,rows)
    }
    fn line(&self,id:N)->Answer<String>{
        if id==0 || id>self.total{return Err("no-row");}
        let mut skip=id-1;
        for p in &self.groups{
            if skip<p.len{
                let n=p.len-skip;
                let h=n*2*p.c*p.c;
                return Ok(format!("row {id} {h} {} {n} {}",h-2*n,2*n));
            }
            skip-=p.len;
        }
        Err("no-row")
    }
    fn find(&self,h:N,j:N)->Answer<String>{
        if j>=h || h>u64::MAX as N || (h-j)%2!=0{return Err("no-row");}
        let n=(h-j)/2;
        let mut count=0;
        for p in &self.groups{
            count+=p.len;
            if n<=p.len && n*2*p.c*p.c==h{return self.line(count-n+1);}
        }
        Err("no-row")
    }
    fn witness(&self,x:N)->Answer<String>{
        if x<self.base || x>2*self.base {return Err("none");}
        let mut more=x-self.base;
        let mut fields=Vec::new();
        for p in &self.groups{
            let target=more.min(tri(p.len));
            // Largest descending prefix that fits, then one smaller weight.
            let step=|k|tri(p.len)-tri(p.len-k);
            let (mut a,mut b)=(0,p.len+1);
            while b>a+1 {
                let k=(a+b)/2;
                if step(k)<=target {a=k;}else{b=k;}
            }
            let extra=target-step(a);
            if extra!=0 && extra>=p.len-a{return Err("arithmetic");}
            fields.push(format!("{a},{extra}"));
            more-=target;
        }
        if more!=0{return Err("arithmetic");}
        Ok(format!("witness {x} {}",join(fields)))
    }
    fn weights(&self)->impl Iterator<Item=N> + '_{
        self.groups.iter().flat_map(|p|(1..=p.len).rev())
    }
    fn count_ways(&self,x:N)->Answer<String>{
        if x<self.base || x>2*self.base{return Ok("ways 0".into());}
        if self.total>120{return Err("outside");}
        // Complementary histories are equally numerous.
        let z=(x-self.base).min(self.base*2-x) as usize;
        let mut v=vec![0u128;z+1];v[0]=1;
        for w in self.weights(){
            let n=w as usize;
            for i in (n..=z).rev(){v[i]+=v[i-n];}
        }
        Ok(format!("ways {}",v[z]))
    }
    fn charge(&self,bits:&str)->Answer<String>{
        if self.total>1024{return Err("outside");}
        let s=if bits=="-" {""}else{bits};
        if s.len() as N!=self.total || !s.bytes().all(|c| c==b'0'||c==b'1'){
            return Err("wrong-replies");
        }
        let fee=s.bytes().zip(self.weights()).fold(self.base,|s,(c,w)|
            if c==b'1'{s+w}else{s});
        Ok(format!("total {fee}"))
    }
}
fn run(line:&str)->Answer<String>{
    if line.len()>2048 || !line.is_ascii(){return Err("syntax");}
    match line.split(' ').collect::<Vec<_>>().as_slice(){
        ["invoice",cap]=>Ok(Sheet::new(num(cap)?)?.quote()),
        ["row",cap,x]=>Sheet::new(num(cap)?)?.line(num(x)?),
        ["find",cap,h,j]=>Sheet::new(num(cap)?)?.find(num(h)?,num(j)?),
        ["witness",cap,x]=>Sheet::new(num(cap)?)?.witness(num(x)?),
        ["ways",cap,x]=>Sheet::new(num(cap)?)?.count_ways(num(x)?),
        ["charge",cap,bits]=>Sheet::new(num(cap)?)?.charge(bits),
        _=>Err("syntax")
    }
}

fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut line = Vec::with_capacity(2048);
    loop {
        line.clear();
        let (mut got,mut overflow) = (false,false);
        loop {
            let buf = input.fill_buf()?;
            if buf.is_empty() { break; }
            got = true;
            let end = buf.iter().position(|b| *b == b'\n');
            let n = end.unwrap_or(buf.len());
            if line.len()+n > 2049 { overflow=true; }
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

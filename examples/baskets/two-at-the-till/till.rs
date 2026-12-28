//! Visibility and disclosure on a single consecutive schedule.
//! Zero means yes, one means no. Output histories run from k down to 1.
use std::io::{self,BufRead};
type N = u128;
type Answer<T> = Result<T,&'static str>;
fn num(s:&str)->Answer<N>{
    if s.is_empty() || s.starts_with('0') && s.len()>1 || !s.bytes().all(|x| x.is_ascii_digit()) {
        return Err("syntax");
    }
    s.parse().map_err(|_| "outside")
}
fn tri(k:N)->N{k*(k+1)/2}
fn flags(k:N,t:N)->Answer<String>{
    if k<2{return Err("shape");}
    if k>u64::MAX as N{return Err("outside");}
    let base=tri(k);
    if t<base || t>base*2{return Ok("none".into());}
    let x=t-base;
    let single=k<=x && x<=tri(k-1) && (k!=4 || x==5);
    let pair=2*k-1<=x && x<=tri(k-2);
    Ok(format!("fit {} {}",u8::from(single),u8::from(pair)))
}
struct Till { k:usize, x:usize, a:usize, b:usize }
impl Till {
    fn new(k:N,t:N,a:N,b:N)->Answer<Self>{
        if k>120{return Err("outside");}
        if a<1 || a>=b || b>k{return Err("shape");}
        let base=tri(k);
        if t<base || t>2*base{return Err("none");}
        Ok(Self{k:k as usize,x:(t-base) as usize,a:a as usize,b:b as usize})
    }
    fn take(&self,w:usize)->bool{w!=self.a && w!=self.b}
    fn remaining(&self,i:usize)->Option<usize>{
        self.x.checked_sub((i%2)*self.a+(i/2)*self.b)
    }
    fn table(&self)->Vec<N>{
        let mut row=vec![0;self.x+1];
        row[0]=1;
        for w in 1..=self.k {
            if self.take(w){
                for y in (w..=self.x).rev(){row[y]+=row[y-w];}
            }
        }
        row
    }
    fn report(&self)->String{
        let row=self.table();
        let mut output=vec![];
        for i in 0..4 {
            let rem=self.remaining(i);
            let ways=rem.map(|j|row[j]).unwrap_or(0);
            if ways==0 {output.push("0:-".to_owned());continue;}
            let mut marks=String::new();
            for w in (1..=self.k).rev(){
                let one=if w==self.a {ways*((i%2) as N)}
                else if w==self.b {ways*((i/2) as N)}
                else {
                    // Divide the free-choice polynomial by (1+z^w).
                    // Coefficient y-w of the quotient counts paths using w.
                    let target=rem.unwrap();
                    let mut used=0;
                    for j in (target%w..target).step_by(w){used=row[j]-used;}
                    used
                };
                marks.push(if one==0 {'0'} else if one==ways {'1'} else {'?'});
            }
            output.push(format!("{ways}:{marks}"));
        }
        output.join(" ")
    }
    fn pick(&self,i:usize,mut id:N)->Answer<String>{
        if i>3{return Err("shape");}
        let mut r=self.remaining(i).ok_or("no-path")?;
        let mut rows=Vec::with_capacity(self.k+1);
        let mut dp=vec![0;r+1];dp[0]=1;
        rows.push(dp.clone());
        for w in 1..=self.k {
            if self.take(w){for y in (w..=r).rev(){dp[y]+=dp[y-w];}}
            rows.push(dp.clone());
        }
        if id>=dp[r]{return Err("no-path");}
        let mut path=String::new();
        for w in (1..=self.k).rev(){
            if w==self.a {path.push(if i%2==0{'0'}else{'1'});}
            else if w==self.b {path.push(if i<2{'0'}else{'1'});}
            else if id<rows[w-1][r]{path.push('0');}
            else {path.push('1');id-=rows[w-1][r];r-=w;}
        }
        if id!=0 || r!=0{return Err("arithmetic");}
        Ok(path)
    }
}
fn run(line:&str)->Answer<String>{
    if line.len()>256 || !line.is_ascii(){return Err("syntax");}
    match line.split(' ').collect::<Vec<_>>().as_slice(){
        ["test",k,t]=>flags(num(k)?,num(t)?),
        ["pair",k,t,a,b]=>Ok(Till::new(num(k)?,num(t)?,num(a)?,num(b)?)?.report()),
        ["pick",k,t,a,b,c,i]=>{
            let x=Till::new(num(k)?,num(t)?,num(a)?,num(b)?)?;
            let cell=num(c)?;
            if cell>3{return Err("shape");}
            x.pick(cell as usize,num(i)?)
        },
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

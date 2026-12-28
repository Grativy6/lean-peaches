//! Read the total first. Bits arrive most significant first. A dash denotes the empty string.
use std::io::{self, BufRead};

fn number(s: &str, max: u32) -> Option<u32> {
    if s.is_empty() || s.len()>7 || (s.len()>1 && s.starts_with('0')) ||
        !s.bytes().all(|c| c.is_ascii_digit()) { return None; }
    s.parse::<u32>().ok().filter(|&n|n<=max)
}
fn row(s: &str,max:u32) -> Option<Vec<u32>> {
    let v: Vec<_>=s.split(',').map(|t|number(t,max)).collect::<Option<_>>()?;
    if v.is_empty() || v.len()>128 {None} else {Some(v)}
}
fn bitwidth(n:u32) -> u32 {u32::BITS-(n-1).leading_zeros()}
fn show(x:u128,k:u32) -> String {
    if k==0 {"-".to_string()} else {format!("{:0width$b}",x,width=k as usize)}
}

struct Plan {
    sizes: Vec<u32>,
    width: u32,
    cut: u32,
    cost: u128,
    best: Option<u32>,
    tail: Vec<u32>,
    base: Vec<u128>,
}

impl Plan {
    fn new(c:Vec<u32>, t:Vec<u32>, b:u32) -> Self {
        let k:Vec<u32>=c.iter().map(|&x|bitwidth(x)).collect();
        let cut=k.iter().zip(&t).map(|(x,y)|x+y).max().unwrap();
        let cost_at=|w:u32|k.iter().zip(&t).map(|(&x,&y)|1u128<<x.max(w.saturating_sub(y))).sum::<u128>();
        let cost=cost_at(b);
        let best=if cost_at(cut)>1u128<<cut {None} else {
            let (mut lo,mut hi)=(0,cut);
            while lo<hi {
                let mid=(lo+hi)/2;
                if cost_at(mid)<=1u128<<mid {hi=mid;} else {lo=mid+1;}
            }
            Some(lo)
        };
        let tail:Vec<_>=k.iter().zip(&t).map(|(&x,&y)|x.max(b.saturating_sub(y))).collect();
        let mut base=vec![0;c.len()];
        let mut order:Vec<_>=(0..c.len()).collect();
        order.sort_by_key(|&i|std::cmp::Reverse(tail[i]));
        let mut cursor=0;
        for i in order {
            let size=1u128<<tail[i];
            assert_eq!(cursor%size,0);
            base[i]=cursor;
            cursor+=size;
        }
        assert_eq!(cursor,cost);
        Self {sizes:c,width:b,cut,cost,best,tail,base}
    }
    fn fits(&self) ->bool {self.cost<=1u128<<self.width}
    fn group(&self,i:usize)->String {
        show(self.base[i]>>self.tail[i],self.width-self.tail[i])
    }
    fn describe(&self)->String {
        let minimum=self.best.map_or("never".to_string(),|x|x.to_string());
        let slots=1u128<<self.width;
        let bill=format!("{} {} {} {}",self.cost,slots,self.cut,minimum);
        if !self.fits(){return format!("over {bill}");}
        let tags=(0..self.sizes.len()).map(|i|self.group(i)).collect::<Vec<_>>();
        format!("fit {bill} {}",tags.join(","))
    }
    fn encode(&self,i:usize,j:u32)->String {
        if !self.fits(){return "unavailable".to_string();}
        if i>=self.sizes.len() || j>=self.sizes[i] {return "absent".to_string();}
        format!("packet {} {} {}",self.group(i),show(j.into(),self.tail[i]),
                show(self.base[i]+u128::from(j),self.width))
    }
    fn read(&self,stream:&str)->Option<String> {
        let text=if stream=="-" {""} else {stream};
        if text.len()>self.width as usize || !text.bytes().all(|x|matches!(x,b'0'|b'1')) {return None;}
        if !self.fits(){return Some("unavailable".to_string());}
        // Check the possible completions of just the received bits.
        let x=if text.is_empty() {0} else {u128::from_str_radix(text,2).ok()?};
        let rest=self.width-text.len() as u32;
        let start=x<<rest;
        let end=(x+1)<<rest;
        let mut pending=false;
        for (i,&left) in self.base.iter().enumerate(){
            let right=left+(1u128<<self.tail[i]);
            if left<=start && end<=right {
                let stop=self.width-self.tail[i];
                if rest!=0 {return Some(format!("total {i} {stop}"));}
                let j=start-left;
                let answer=if j<u128::from(self.sizes[i]) {"ledger"} else {"unused"};
                return Some(format!("{answer} {i} {stop} {j}"));
            }
            if start<right && left<end {pending=true;}
        }
        Some((if pending {"wait"} else {"unassigned"}).to_string())
    }
}

fn answer(line:&str)->Option<String> {
    if line.len()>2048 || !line.bytes().all(|b|(32..=126).contains(&b)) { return None; }
    let f:Vec<_>=line.split_whitespace().collect();
    if f.len()<4 {return None;}
    let b=number(f[1],84)?;
    let c=row(f[2],1_000_000)?;
    let t=row(f[3],64)?;
    if c.len()!=t.len() || c.contains(&0) {return None;}
    let p=Plan::new(c,t,b);
    match (f[0],f.len()) {
        ("plan",4)=>Some(p.describe()),
        ("write",6)=>Some(p.encode(number(f[4],128)? as usize,number(f[5],1_000_000)?)),
        ("read",5)=>p.read(f[4]),
        _=>None
    }
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().split(b'\n') {
        let line=line?;
        let trimmed=line.strip_suffix(b"\r").unwrap_or(&line);
        let s=std::str::from_utf8(trimmed).ok().and_then(answer);
        println!("{}",s.as_deref().unwrap_or("invalid"));
    }
    Ok(())
}

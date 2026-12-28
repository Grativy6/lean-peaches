//! A second reader for two-state evidence. Keep two literals for each cut.
//! Links identify literals in pairs. Identifying a literal with its opposite
//! makes the evidence inconsistent. No graph traversal or external libraries.
#![forbid(unsafe_code)]
use std::io::{self,BufRead};
use std::collections::BTreeSet;
fn integer(s:&str,limit:usize)->Option<usize>{
    let n=s.parse::<usize>().ok()?;
    (n<limit&&n.to_string()==s).then_some(n)
}
fn class(i:usize)->usize{if (15..=27).contains(&i){i-14}else{0}}
struct Sheet([usize;86]);
impl Sheet {
    fn init()->Self{Self(std::array::from_fn(|i|i))}
    fn merge(&mut self,a:usize,b:usize){
        let (r,s)=(self.0[a],self.0[b]);
        if r!=s {for p in &mut self.0{if *p==r{*p=s}}}
    }
    fn relate(&mut self,i:usize,j:usize,opposite:usize){
        self.merge(i*2,j*2+opposite);
        self.merge(i*2+1,j*2+(1-opposite));
    }
    fn count(&self)->u64{
        if self.0.chunks_exact(2).any(|pair|pair[0]==pair[1]){return 0}
        let leaders=self.0.iter().copied().collect::<BTreeSet<_>>().len();
        1u64<<(leaders/2)
    }
}
fn read(line:&str)->Option<String>{
    let mut it=line.split_ascii_whitespace();
    let op=it.next()?;
    if op=="vary"{
        let word=it.next()?;
        if word.len()!=43 || !word.bytes().all(|b|b==b'0'||b==b'1')||it.next().is_some(){return None;}
        let mut slots=[1;14];
        for (i,b)in word.bytes().enumerate(){if b==b'1'{slots[class(i)]=2;}}
        return Some(slots.iter().sum::<u32>().to_string())
    }
    if op!="audit"{return None}
    let mut same:Vec<Vec<(usize,usize)>>=vec![vec![];32];
    for i in 0..43 {
        let (a,b)=it.next()?.split_once(',')?;
        for (t,s)in [a,b].into_iter().enumerate(){same[integer(s,32)?].push((i,t));}
    }
    let mut live=Sheet::init();
    for (n,token) in it.enumerate(){
        if n>=4096{return None;}
        let mut s=token.split(',');
        let i=integer(s.next()?,43)?;let j=integer(s.next()?,43)?;
        let xor=integer(s.next()?,2)?;
        if s.next().is_some(){return None;}
        live.relate(i,j,xor);
    }
    let initial=live.count();
    if initial==0{return Some("inconsistent 0 0 unresolved".into());}
    let mut blind="yes";
    for group in same{
        for (p,&(i,x)) in group.iter().enumerate(){
            for &(j,y)in &group[..p]{
                if class(i)!=class(j){
                    blind="no";
                    // Equal marks at incompatible cuts require two distinct modes.
                    live.merge(2*i+x,2*j+1-y);
                    live.merge(2*i+1-x,2*j+y);
                }
            }
        }
    }
    let accepted=live.count();
    let status=if accepted==0{"broken"}else if accepted==initial{"clear"}else{"open"};
    Some(format!("{status} {initial} {accepted} {blind}"))
}
fn main()->io::Result<()>{
    for line in io::stdin().lock().lines(){println!("{}",read(&line?).unwrap_or_else(||"invalid".into()));}
    Ok(())
}

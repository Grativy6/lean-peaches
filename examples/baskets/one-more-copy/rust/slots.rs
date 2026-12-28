//! Structural feasibility of a recheck. No evidence is changed or written.
//! 0 conflicts, 1..k required, k+1 a compatible extra. Positions are labeled.
use std::io::{self, BufRead};
fn integer(s: &str) -> Option<usize> {
    let n=s.parse::<usize>().ok()?;
    (n.to_string()==s).then_some(n)
}
fn labels(s:&str,k:usize) -> Option<Vec<usize>> {
    if s=="-" {return Some(vec![]);}
    s.split(',').map(|s|integer(s).filter(|&x|x<=k+1)).collect()
}
fn csv(v:&[usize])->String {
    if v.is_empty() {"-".into()} else {v.iter().map(usize::to_string).collect::<Vec<_>>().join(",")}
}
struct Sheet {
    k:usize,
    original:Vec<usize>,
    locks:Vec<bool>,
    edits:usize,
    additions:usize,
}
impl Sheet {
    fn audit(&self)->String {
        let (k,x,l)=(self.k,&self.original,&self.locks);
        let mut covered=vec![false;k+2];
        let mut conflict=vec![];
        let mut frozen=vec![];
        let mut free=0;
        for (i,&kind) in x.iter().enumerate(){
            if kind==0 {conflict.push(i+1);}
            if l[i] {
                covered[kind]=true;
                if kind==0 {frozen.push(i+1);}
            } else {free+=1;}
        }
        let gaps=(1..=k).filter(|&j|!covered[j]).count();
        let mut slack=vec![];
        // Keep one old witness for every kind still needed after counting locks.
        for (i,&kind) in x.iter().enumerate(){
            if l[i]||kind==0{continue;}
            if kind>k||covered[kind]{slack.push(i+1);}else{covered[kind]=true;}
        }
        let need=(1..=k).filter(|&j|!covered[j]).collect::<Vec<_>>();
        let (b,m)=(conflict.len(),need.len());
        let veto=!frozen.is_empty();
        let score=(veto as usize) | (((gaps>free+self.additions) as usize)<<1)
            | (((b>self.edits) as usize)<<2) | (((m>self.edits+self.additions) as usize)<<3);
        let mut out=format!("score {score} free {free} gaps {gaps} bad {} missing {} locked {}",csv(&conflict),csv(&need),csv(&frozen));
        if veto {out.push_str(" impossible");return out;}
        let total=b.max(m);
        let floor=gaps.saturating_sub(free);
        let ceiling=total-b;
        assert!(floor<=ceiling);
        out.push_str(&format!(" total {total} oldMin {b} newRange {floor}..{ceiling}"));
        if score!=0{return out;}
        // Within the submitted budgets prefer fewer changes to existing slots.
        let new=self.additions.min(ceiling);
        let old=total-new;
        let mut proposal=x.clone();
        let mut work=conflict;
        work.extend(slack.into_iter().take(old-b));
        assert_eq!(work.len(),old);
        for (pos,&id) in work.iter().enumerate(){
            proposal[id-1]=need.get(pos).copied().unwrap_or(k+1);
        }
        proposal.extend(need.iter().skip(old));
        assert_eq!(self.check(&proposal),format!("fits old {old} new {new}"));
        out.push_str(&format!(" use {old} {new} plan {}",csv(&proposal)));
        out
    }
    fn check(&self,after:&[usize])->String {
        let n=self.original.len();
        if after.len()<n{return "short".into();}
        let mut old=0;
        let new=after.len()-n;
        let mut hits=vec![false;self.k+2];
        for (i,&v) in after.iter().enumerate(){
            if i<n&&v!=self.original[i] {
                if self.locks[i]{return format!("lock {}",i+1);}
                old+=1;
            }
            if v==0{return format!("bad {}",i+1);}
            hits[v]=true;
        }
        for (j,&seen) in hits.iter().enumerate().take(self.k+1).skip(1){
            if !seen{return format!("missing {j}");}
        }
        let verdict=if old<=self.edits&&new<=self.additions {"fits"} else {"budget"};
        format!("{verdict} old {old} new {new}")
    }
}

fn answer(line:&str)->Option<String>{
    if !line.is_ascii()||line.len()>65536{return None;}
    let mut data=line.split_ascii_whitespace();
    let verb=data.next()?;
    let k=integer(data.next()?)?;
    let edits=integer(data.next()?)?;
    let additions=integer(data.next()?)?;
    if k>4096||edits>4096||additions>4096{return None;}
    let original=labels(data.next()?,k)?;
    if original.len()>4096{return None;}
    let raw=data.next()?;
    let locks=if raw=="-" {vec![]} else {
        raw.bytes().map(|v|match v{b'0'=>Some(false),b'1'=>Some(true),_=>None}).collect::<Option<Vec<_>>>()?
    };
    if locks.len()!=original.len(){return None;}
    let sheet=Sheet{k,edits,additions,original,locks};
    let reply=match verb{
        "audit"=>sheet.audit(),
        "check"=>{
            let after=labels(data.next()?,k)?;
            if after.len()>8192{return None;}
            sheet.check(&after)
        },
        _=>return None
    };
    if data.next().is_some(){return None;}
    Some(reply)
}
fn main(){
    for line in io::stdin().lock().lines(){
        let Ok(s)=line else{break;};
        println!("{}",answer(&s).as_deref().unwrap_or("invalid"));
    }
}

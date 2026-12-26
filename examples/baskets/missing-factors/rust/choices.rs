//! Compare logs by counting rows that are still removable.
//! The swap operation computes the new count from one changed prefix.
use std::io::{self,BufRead};
fn num(s:&str)->Option<usize>{
    let x=s.parse::<usize>().ok()?;
    (x.to_string()==s).then_some(x)
}
fn id(i:usize)->u64{1u64<<i}
fn labels(s:&str,m:usize)->Option<Vec<usize>>{
    let mut v=vec![];
    if s!="-"{
        for p in s.split(','){
            let i=num(p)?.checked_sub(1)?;
            if i>=m||v.contains(&i){return None}
            v.push(i)
        }
    }
    Some(v)
}

fn list(v:&[u64])->String{
    if v.is_empty(){return "-".to_owned()}
    v.iter().map(u64::to_string).collect::<Vec<_>>().join(",")
}

struct Table{positive:Vec<(usize,u64)>,all:u64}
impl Table {
    fn build(t:usize,k:usize,rows:&[usize])->Self{
        let mut positive=vec![];
        for q in 0usize..1usize<<t {
            if q.count_ones() as usize>k{continue}
            let mut yes=0;
            for (i,r) in rows.iter().enumerate(){
                if q&r==0 {yes|=id(i)}
            }
            if yes!=0 {positive.push((q,yes))}
        }
        Self{positive,all:id(rows.len())-1}
    }
    fn removable(&self,live:u64)->u64{
        let mut movable=live;
        for &(_,owners) in &self.positive {
            let hits=owners&live;
            if hits.is_power_of_two(){movable &= !hits}
        }
        movable
    }
}

fn inspect(t:usize,k:usize,rows:&[usize],drops:&[usize],pos:Option<usize>)->Option<String>{
    let m=rows.len();
    let table=Table::build(t,k,rows);
    let target=drops.iter().fold(table.all,|s,&j|s^id(j));
    if let Some(&(v,_))=table.positive.iter().find(|(_,owners)|owners&target==0){
        return Some(format!("lost {v}"))
    }
    let extra=table.removable(target);
    if extra!=0{return Some(format!("extra {}",extra.trailing_zeros()+1))}
    let mut live=table.all;
    let mut masks=vec![];
    let mut factors=vec![];
    let mut denominator=1u128;
    let mut change=0;
    for (i,&j) in drops.iter().enumerate(){
        let choices=table.removable(live);
        if choices&id(j)==0{return None}
        let f=choices.count_ones();
        masks.push(choices);
        factors.push(u64::from(f));
        denominator=denominator.checked_mul(u128::from(f))?;
        if pos==Some(i){change=table.removable(live^id(drops[i+1]))}
        live^=id(j);
    }
    let factorial=(1..=m as u128).product::<u128>();
    if denominator==0||factorial%denominator!=0{return None}
    let histories=factorial/denominator;
    let missing=(1..=m as u64).filter(|v|!factors.contains(v)).collect::<Vec<_>>();
    if missing.len()+drops.len()!=m{return None}
    let mut report=format!("ok {histories} {} {} {}",list(&factors),list(&missing),list(&masks));
    if let Some(p)=pos{
        let before=u128::from(factors[p+1]);
        let after=u128::from(change.count_ones());
        let mass=histories.checked_mul(before)?;
        if after==0||mass%after!=0{return None}
        report.push_str(&format!(" | {before} {after} {change} {}",mass/after));
    }
    Some(report)
}

fn process(text:&str)->Option<String>{
    let mut f=text.split_ascii_whitespace();
    let mode=f.next()?;
    let t=num(f.next()?)?;
    let k=num(f.next()?)?;
    if t>17||k>17{return None}
    let drops=f.next()?;
    let pos=match mode{
        "count"=>None,
        "swap"=>Some(num(f.next()?)?.checked_sub(1)?),
        _=>return None
    };
    let mut rows=vec![];
    for w in f{
        if rows.len()>=34{return None}
        let mut mask=0;
        if t==0{if w!="-"{return None}}
        else{
            if w.len()!=t{return None}
            for (j,v) in w.bytes().enumerate(){
                match v{b'0'=>(),b'1'=>mask|=1<<j,_=>return None}
            }
        }
        rows.push(mask)
    }
    let omitted=labels(drops,rows.len())?;
    if pos.is_some_and(|p|p>=omitted.len().saturating_sub(1)){return None}
    inspect(t,k,&rows,&omitted,pos)
}
fn main(){
    for line in io::stdin().lock().lines(){
        println!("{}",process(&line.unwrap()).as_deref().unwrap_or("invalid"))
    }
}

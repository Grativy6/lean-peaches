//! Exact endpoint counts and mixed-radix indexing for one fixed omission order.
//! Quote IDs start at 1. Rank labels start at 0. 34! fits in u128.
use std::io::{self,BufRead};
use std::fmt::Write;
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
fn show(order:&[usize])->String{
    if order.is_empty(){return "-".to_owned()}
    order.iter().map(|i|(i+1).to_string()).collect::<Vec<_>>().join(",")
}

struct Schedule{
    omitted:Vec<usize>,
    // (original ID, earliest number of omissions, test mask)
    waits:Vec<(usize,usize,usize)>,
    total:u128,
}
impl Schedule{
    fn pick(&self,mut code:u128)->Option<Vec<usize>>{
        if code>=self.total{return None}
        let mut order=self.omitted.clone();
        let mut slots=Vec::new();
        for (j,&(i,h,_)) in self.waits.iter().enumerate().rev(){
            let width=(self.omitted.len()+j-h+1) as u128;
            slots.push((i,h+(code%width) as usize));
            code/=width;
        }
        for &(i,p) in slots.iter().rev(){order.insert(p,i)}
        Some(order)
    }
    fn rank(&self,mut w:Vec<usize>)->Option<u128>{
        let mut code=0u128;
        let mut factor=1u128;
        for &(i,h,_) in self.waits.iter().rev(){
            let p=w.iter().position(|&x|x==i)?;
            code=code.checked_add(factor.checked_mul(p.checked_sub(h)? as u128)?)?;
            factor=factor.checked_mul(w.len().checked_sub(h)? as u128)?;
            w.remove(p);
        }
        (w==self.omitted).then_some(code)
    }
    fn summary(&self)->String{
        let mut s=format!("ok {}",self.total);
        for &(i,h,x) in &self.waits{write!(&mut s," {}:{h}:{x}",i+1).unwrap()}
        s
    }
}

fn plan(t:usize,k:usize,rows:&[usize],omitted:Vec<usize>)->Result<Schedule,String>{
    let b=omitted.len();
    let mut keep=(1u64<<rows.len())-1;
    let mut pos=vec![0;rows.len()];
    for (j,&i) in omitted.iter().enumerate(){pos[i]=j+1;keep^=id(i)}
    let mut min=vec![None;rows.len()];
    // Consider every admissible review. A sole survivor can rely on it
    // after the last omitted rival is gone. Choose its earliest such test.
    for x in 0usize..1usize<<t{
        if x.count_ones() as usize>k{continue}
        let mut hits=0;
        let mut h=0;
        for (i,&word) in rows.iter().enumerate(){
            if word & x==0{hits|=id(i);h=h.max(pos[i])}
        }
        let winners=hits&keep;
        if hits!=0&&winners==0{return Err(format!("lost {x}"))}
        if winners.count_ones()==1{
            let i=winners.trailing_zeros() as usize;
            let score=(h,x.count_ones(),x);
            if min[i].is_none_or(|old|score<old){min[i]=Some(score)}
        }
    }
    let mut waits=vec![];
    for (i,cost) in min.into_iter().enumerate(){
        if keep & id(i)==0 {continue}
        let Some((h,_,x))=cost else{return Err(format!("extra {}",i+1))};
        waits.push((i,h,x))
    }
    waits.sort_unstable_by_key(|&(i,h,_)|(b-h,i));
    let mut total=1u128;
    for (j,&(_,h,_)) in waits.iter().enumerate(){
        total=total.checked_mul((b+j+1-h) as u128).ok_or("overflow")?;
    }
    Ok(Schedule{omitted,waits,total})
}

fn process(text:&str)->Option<String>{
    let mut f=text.split_ascii_whitespace();
    let mode=f.next()?;
    let t=num(f.next()?)?;
    let k=num(f.next()?)?;
    if t>17||k>17{return None}
    let drops=f.next()?;
    let mut rank=None;
    let mut order=None;
    match mode{
        "count"=>(),
        "pick"=>{
            let field=f.next()?;
            let n=field.parse::<u128>().ok()?;
            if n.to_string()!=field{return None}
            rank=Some(n)
        }
        "locate"=>order=Some(f.next()?),
        _=>return None,
    }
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
    let candidate=if let Some(w)=order{
        let v=labels(w,rows.len())?;
        if v.len()!=rows.len(){return None}
        Some(v)
    }else{None};
    let result=match plan(t,k,&rows,omitted){
        Ok(s)=>s, Err(reason)=>return Some(reason),
    };
    if let Some(z)=rank{
        return Some(result.pick(z).map_or_else(||"outside".to_owned(),|v|show(&v)))
    }
    if let Some(s)=candidate{
        return Some(result.rank(s).map_or_else(||"outside".to_owned(),|v|v.to_string()))
    }
    Some(result.summary())
}
fn main(){
    for line in io::stdin().lock().lines(){
        println!("{}",process(&line.unwrap()).as_deref().unwrap_or("invalid"))
    }
}

//! At least one of these rows must precede the survivor.
//! Inspect an individual group directly or list every indispensable group.
use std::io::{self,BufRead};
use std::fmt::Write;
fn num(s:&str)->Option<usize>{
    let x=s.parse::<usize>().ok()?;
    (x.to_string()==s).then_some(x)
}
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


#[derive(Default)]
struct Gate { tests:Vec<(Vec<usize>,usize)> }

impl Gate{
    fn works(&self,group:&[bool])->bool{
        self.tests.iter().all(|(v,_)|v.iter().any(|&j|group[j]))
    }
    fn minimize(&self,group:&mut [bool]){
        for i in (0..group.len()).rev(){
            if group[i]{
                group[i]=false;
                if !self.works(group){group[i]=true}
            }
        }
    }
    // A singleton rival set forces that member into every required group.
    // If these forced members already hit all tests the group is unique.
    fn all(&self,kept:&[bool])->Option<Vec<Vec<usize>>>{
        let mut forced=vec![false;kept.len()];
        for (v,_) in &self.tests{
            if v.is_empty(){return Some(vec![])}
            if v.len()==1{forced[v[0]]=true}
        }
        if self.works(&forced){return Some(vec![present(&forced)])}
        let free=(0..kept.len()).filter(|&i|!kept[i]&&!forced[i]).collect::<Vec<_>>();
        if free.len()>16{return None}
        let end=1usize<<free.len();
        let mut possible=vec![false;end];
        let mut positions=vec![0;kept.len()];
        for (j,&i) in free.iter().enumerate(){positions[i]=1<<j}
        for (v,_) in &self.tests{
            if !v.iter().any(|&i|forced[i]){
                let mask=v.iter().fold(0,|a,&i|a|positions[i]);
                possible[end-1-mask]=true;
            }
        }
        // All subsets of a group disjoint from one witness also fail.
        for j in 0..free.len(){
            let step=1usize<<j;
            for part in possible.chunks_exact_mut(2*step){
                let (a,b)=part.split_at_mut(step);
                for (x,y) in a.iter_mut().zip(b){*x|=*y}
            }
        }
        let mut out=vec![];
        for v in 0..end{
            if possible[v] || (0..free.len()).any(|j|v>>j&1!=0&&!possible[v^(1<<j)]){continue}
            let mut set=forced.clone();
            for (j,&i) in free.iter().enumerate(){if v>>j&1!=0{set[i]=true}}
            out.push(present(&set));
        }
        out.sort_unstable_by_key(|v|(v.len(),v.clone()));
        Some(out)
    }
}

fn present(s:&[bool])->Vec<usize>{(0..s.len()).filter(|&i|s[i]).collect()}

fn probe(keep:&[bool],i:usize,group:&[bool])->Vec<usize>{
    let mut seq=(0..keep.len()).collect::<Vec<_>>();
    seq.sort_unstable_by_key(|&j|(if j==i{1}else if keep[j]{3}else if group[j]{2}else{0},j));
    seq
}

fn gates(t:usize,k:usize,rows:&[usize],keep:&[bool])->Result<Vec<Gate>,String>{
    let mut out=(0..rows.len()).map(|_|Gate::default()).collect::<Vec<_>>();
    for x in 0usize..1usize<<t{
        if x.count_ones() as usize>k{continue}
        let mut rest=Vec::new();
        let mut owner=None;
        let mut shared=false;
        for (i,word) in rows.iter().enumerate(){
            if word&x!=0{continue}
            if !keep[i]{rest.push(i)}
            else if owner.is_none(){owner=Some(i)}
            else{shared=true;break}
        }
        if shared{continue}
        if let Some(i)=owner{out[i].tests.push((rest,x))}
        else if !rest.is_empty(){return Err(format!("lost {x}"))}
    }
    for (i,q) in out.iter().enumerate(){
        if keep[i]&&q.tests.is_empty(){return Err(format!("extra {}",i+1))}
    }
    Ok(out)
}

fn process(text:&str)->Option<String>{
    let mut f=text.split_ascii_whitespace();
    let mode=f.next()?;
    let t=num(f.next()?)?;
    let k=num(f.next()?)?;
    if t>17||k>17{return None}
    let list=f.next()?;
    let check=match mode{
        "groups"=>None,
        "inspect"=>Some((num(f.next()?)?.checked_sub(1)?,f.next()?)),
        _=>return None,
    };
    let mut rows=vec![];
    for w in f{
        if rows.len()>=320{return None}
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
    let m=rows.len();
    let mut keep=vec![false;m];
    for i in labels(list,m)?{keep[i]=true}
    let mut members=vec![false;m];
    if let Some((i,group))=check{
        if i>=m||!keep[i]{return None}
        for j in labels(group,m)?{if keep[j]{return None}members[j]=true}
    }
    let rows=match gates(t,k,&rows,&keep){
        Ok(r)=>r,Err(why)=>return Some(why)
    };
    if let Some((i,_))=check{
        let gate=&rows[i];
        let order=probe(&keep,i,&members);
        if !gate.works(&members){return Some(format!("optional {}",show(&order)))}
        let mut reduced=members.clone();
        gate.minimize(&mut reduced);
        if members!=reduced{return Some(format!("redundant {}",show(&present(&reduced))))}
        let mut ans=format!("essential {} |",show(&order));
        for j in present(&members){
            let test=gate.tests.iter().filter(|(v,_)|v.contains(&j)&&v.iter().all(|&x|x==j||!members[x]))
                .map(|(_,x)|*x).min_by_key(|a|(a.count_ones(),*a))?;
            write!(&mut ans," {}:{test}",j+1).unwrap()
        }
        return Some(ans)
    }
    let mut width=0;
    let mut ans=String::new();
    for i in present(&keep){
        let Some(all)=rows[i].all(&keep) else{return Some("limit".to_owned())};
        for group in all{
            width=width.max(group.len());
            write!(&mut ans," {}:{}",i+1,show(&group)).unwrap()
        }
    }
    Some(format!("ok {width} |{ans}"))
}
fn main(){
    for line in io::stdin().lock().lines(){
        println!("{}",process(&line.unwrap()).as_deref().unwrap_or("invalid"))
    }
}

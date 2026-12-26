//! Find compulsory pairs and test whether they determine a review.
//! Quote positions and query IDs are one-based. Masks use the low bit first.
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


fn probe(m:usize,kept:u64,i:usize,before:u64)->Vec<usize>{
    let mut seq=(0..m).collect::<Vec<_>>();
    seq.sort_unstable_by_key(|&j| (if j==i {1} else if kept&id(j)!=0 {3}
                                 else if before&id(j)!=0 {0} else {2},j));
    seq
}

#[derive(Default)]
struct Row{
    need:u64,
    tests:Vec<(u64,usize)>,
}
impl Row{
    fn submit(&mut self,rivals:u64,items:usize){
        self.need=if self.tests.is_empty(){rivals}else{self.need&rivals};
        self.tests.push((rivals,items));
    }
    fn reason(&self,prior:u64)->Option<usize>{
        self.tests.iter().filter(|(r,_)|r & !prior==0).map(|&(_,x)|x)
            .min_by_key(|&v|(v.count_ones(),v))
    }
    fn alternatives(&self)->String{
        let mut checks=self.tests.clone();
        checks.sort_unstable_by_key(|&(r,v)|(r.count_ones(),r,v.count_ones(),v));
        let mut keep=vec![];
        let mut out=String::from("reasons");
        for (r,v) in checks{
            if keep.iter().any(|&a|a & r==a){continue}
            keep.push(r);
            write!(&mut out," {r}:{v}").unwrap()
        }
        out
    }
}

struct Policy{rows:Vec<Row>,kept:u64}
impl Policy{
    fn build(t:usize,k:usize,flags:&[usize],kept:u64)->Result<Self,String>{
        let mut rows=(0..flags.len()).map(|_|Row::default()).collect::<Vec<_>>();
        for v in 0usize..1usize<<t{
            if v.count_ones() as usize>k{continue}
            let mut hits=0;
            for (i,&mask) in flags.iter().enumerate(){if v&mask==0{hits|=id(i)}}
            let left=hits&kept;
            if hits!=0 && left==0{return Err(format!("lost {v}"))}
            if left.is_power_of_two(){rows[left.trailing_zeros() as usize].submit(hits^left,v)}
        }
        for (i,r) in rows.iter().enumerate(){
            if kept&id(i)!=0 && r.tests.is_empty(){return Err(format!("extra {}",i+1))}
        }
        Ok(Self{rows,kept})
    }
    fn summary(&self)->String{
        let mut first=None;
        let mut rows=String::new();
        for (i,r) in self.rows.iter().enumerate(){
            if self.kept&id(i)==0{continue}
            let value=match r.reason(r.need){
                Some(n)=>n.to_string(),
                None=>{first.get_or_insert(i);"-".to_string()}
            };
            write!(&mut rows," {}:{}:{}",i+1,r.need,value).unwrap();
        }
        if let Some(i)=first{
            let seq=probe(self.rows.len(),self.kept,i,self.rows[i].need);
            format!("gap {} {} |{rows}",i+1,show(&seq))
        }else{format!("exact |{rows}")}
    }
    fn inspect(&self,order:&[usize])->String{
        let mut past=0;
        let mut gap=None;
        for &i in order{
            if self.kept&id(i)!=0{
                let r=&self.rows[i];
                let late=r.need&!past;
                if late!=0{return format!("pair {} {}",late.trailing_zeros()+1,i+1)}
                if gap.is_none() && r.reason(past).is_none(){gap=Some(i+1)}
            }
            past|=id(i);
        }
        gap.map_or_else(||"works".to_owned(),|i|format!("choice {i}"))
    }
}
fn process(text:&str)->Option<String>{
    let mut f=text.split_ascii_whitespace();
    let mode=f.next()?;
    let t=num(f.next()?)?;
    let k=num(f.next()?)?;
    if t>17||k>17{return None}
    let keep=f.next()?;
    let input=match mode{
        "pairs"=>None,
        "order"|"before"|"reasons"=>Some(f.next()?),
        _=>return None,
    };
    let mut rows=vec![];
    for w in f{
        if rows.len()>=64{return None}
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
    let kept=labels(keep,m)?.into_iter().fold(0,|mask,i|mask|id(i));
    let args=match input{Some(v)=>labels(v,m)?,None=>vec![]};
    if (mode=="before"&&args.len()!=2)||(mode=="order"&&args.len()!=m)
      ||(mode=="reasons"&&(t>10||args.len()!=1||kept&id(args[0])==0)){return None}
    let p=match Policy::build(t,k,&rows,kept){Ok(p)=>p,Err(why)=>return Some(why)};
    Some(match mode{
        "pairs"=>p.summary(),
        "reasons"=>p.rows[args[0]].alternatives(),
        "before"=>{
            let (j,i)=(args[0],args[1]);
            if p.rows[i].need&id(j)!=0{"required".to_owned()}
            else{format!("reverse {}",show(&probe(m,kept,i,!id(j))))}
        }
        "order"=>p.inspect(&args),
        _=>return None
    })
}
fn main(){
    for line in io::stdin().lock().lines(){
        println!("{}",process(&line.unwrap()).as_deref().unwrap_or("invalid"))
    }
}

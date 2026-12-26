//! Counts and lexicographic schedules with no omission order supplied.
//! Row IDs start at one. Schedule labels start at zero.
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
fn show(order:&[usize])->String{
    if order.is_empty(){return "-".to_owned()}
    order.iter().map(|i|(i+1).to_string()).collect::<Vec<_>>().join(",")
}

struct Reader {
    m:usize,
    keep:u64,
    drop_bit:Vec<usize>,
    ready:Vec<u64>,
    totals:Vec<u128>,
}

// Never form q*sum first. Even when the exact result fits, that product can overflow.
fn checked_step(q:u128,sum:u128,b:u128)->Option<u128>{
    if b==0{return None}
    let low=(sum%b).checked_mul(q)?;
    if low%b!=0{return None}
    (sum/b).checked_mul(q)?.checked_add(low/b)
}
impl Reader {
    fn create(t:usize,k:usize,rows:&[usize],keep:u64)->Result<Reader,String>{
        let m=rows.len();
        let mut drops=0;
        let mut drop_bit=vec![0;m];
        for (i,b) in drop_bit.iter_mut().enumerate(){
            if keep&id(i)==0{
                *b=1usize<<drops;
                drops+=1;
            }
        }
        if drops>20{return Err("limit".to_owned())}
        let width=1usize<<drops;
        let mut ready=vec![0u64;width];
        for a in 0usize..1usize<<t{
            if a.count_ones() as usize>k {continue}
            let mut kept=0u64;
            let mut rivals=0usize;
            for (i,&w) in rows.iter().enumerate(){
                if w&a==0{kept |= keep&id(i);rivals |= drop_bit[i]}
            }
            if kept==0 && rivals!=0{return Err(format!("lost {a}"))}
            if kept.is_power_of_two(){ready[rivals]|=kept}
        }
        // Each test releases its survivor once all its omitted rivals have gone.
        for bit in 0..drops{
            let step=1usize<<bit;
            for block in ready.chunks_exact_mut(2*step){
                let (a,b)=block.split_at_mut(step);
                for (v,w) in a.iter().zip(b.iter_mut()){*w |= v}
            }
        }
        let redundant=keep & !ready[width-1];
        if redundant!=0{return Err(format!("extra {}",redundant.trailing_zeros()+1))}
        let mut totals=vec![0u128;width];
        totals[width-1]=(1..=u128::from(keep.count_ones())).product();
        for removed in (0..width-1).rev(){
            let q=(m as u128)-u128::from(removed.count_ones());
            let mobile=q-u128::from(ready[removed].count_ones());
            let mut todo=(width-1)^removed;
            let mut sum=0u128;
            while todo!=0{
                let b=todo&todo.wrapping_neg();
                sum=sum.checked_add(totals[removed|b]).ok_or("overflow")?;
                todo^=b;
            }
            totals[removed]=checked_step(q,sum,mobile).ok_or("arithmetic")?;
        }
        Ok(Reader{m,keep,drop_bit,ready,totals})
    }
    // The memo keeps every survivor pending. Undo the extra slots belonging
    // to survivors that were already examined and kept on this particular path.
    fn residual(&self,removed:usize,retired:usize)->u128{
        let mut value=self.totals[removed];
        let q=self.m-removed.count_ones() as usize;
        for j in 0..retired{
            let width=(q-j) as u128;
            assert_eq!(value%width,0);
            value/=width;
        }
        value
    }
    fn next(&self,i:usize,removed:usize,retired:usize)->Option<(usize,usize,u128)>{
        let (r,k)=if self.keep&id(i)!=0 {
            if self.ready[removed]&id(i)==0{return None}
            (removed,retired+1)
        }else{(removed|self.drop_bit[i],retired)};
        Some((r,k,self.residual(r,k)))
    }
    fn pick(&self,mut label:u128)->Option<Vec<usize>>{
        if label>=self.totals[0]{return None}
        let mut out=Vec::with_capacity(self.m);
        let (mut seen,mut removed,mut kept)=(0u64,0,0);
        for _ in 0..self.m{
            let mut picked=None;
            for i in 0..self.m{
                if seen&id(i)!=0{continue}
                let Some((r,k,count))=self.next(i,removed,kept) else{continue};
                if label<count{picked=Some((i,r,k));break}
                label-=count;
            }
            let (i,r,k)=picked?;
            seen|=id(i);removed=r;kept=k;
            out.push(i);
        }
        Some(out)
    }
    fn rank(&self,order:Vec<usize>)->Option<u128>{
        let (mut seen,mut removed,mut kept,mut result)=(0u64,0,0,0u128);
        for i in order{
            for j in 0..i{
                if seen&id(j)!=0{continue}
                if let Some((_,_,n))=self.next(j,removed,kept){result=result.checked_add(n)?}
            }
            let (r,k,_)=self.next(i,removed,kept)?;
            seen|=id(i);removed=r;kept=k
        }
        Some(result)
    }
    fn summary(&self)->String{
        let counts=(0..self.m).map(|i|self.next(i,0,0).map_or(0,|x|x.2).to_string()).collect::<Vec<_>>();
        format!("ok {} {} {} | {}",self.totals[0],self.totals.len(),self.ready[0],counts.join(","))
    }
}

fn process(text:&str)->Option<String>{
    let mut f=text.split_ascii_whitespace();
    let mode=f.next()?;
    let t=num(f.next()?)?;
    let k=num(f.next()?)?;
    if t>17||k>17{return None}
    let selection=f.next()?;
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
    let keep=labels(selection,rows.len())?.iter().fold(0u64,|z,&i|z|id(i));
    let candidate=if let Some(w)=order{
        let v=labels(w,rows.len())?;
        if v.len()!=rows.len(){return None}
        Some(v)
    }else{None};
    let result=match Reader::create(t,k,&rows,keep){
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

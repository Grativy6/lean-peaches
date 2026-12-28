//! One fixture, every possible diagnostic. No edit to any original value.
//! Search two increasing lock lists. For a fixed amount of space wasted by
//! protected duplicates, prefer the mask that leaves more open positions.
use std::io::{self,BufRead};

fn number(s:&str)->Option<usize>{
    let v=s.parse::<usize>().ok()?;
    (s==v.to_string()).then_some(v)
}
struct File {
    k:usize,
    n:usize,
    bad:Vec<usize>,
    surplus:Vec<usize>,
    groups:Vec<Vec<usize>>,
    m:usize,
}

impl File {
    fn new(k:usize,data:&[usize])->Self{
        let mut by=vec![vec![];k+2];
        for (i,&x) in data.iter().enumerate(){by[x].push(i);}
        let bad=std::mem::take(&mut by[0]);
        let surplus=by.pop().unwrap();
        by.remove(0);
        let m=by.iter().filter(|xs|xs.is_empty()).count();
        by.retain(|xs|xs.len()>1);
        // Stable tie order by type. Locking extra copies spends space without
        // securing another kind. Exhaust the largest block first.
        by.sort_by_key(|v|std::cmp::Reverse(v.len()));
        File{k,n:data.len(),bad,surplus,groups:by,m}
    }

    fn targets(&self,usable:bool)->Vec<Option<String>>{
        let mut found=vec![None;16];
        let b=self.bad.len();
        for veto in [false,true]{
            if veto && b==0{continue;}
            let mut bits=vec![b'0';self.n];
            let mut schedule=vec![];
            if veto{schedule.extend(self.bad.iter().map(|&i|(i,false)));}
            schedule.extend(self.surplus.iter().map(|&i|(i,false)));
            for block in &self.groups {
                for (nth,&i) in block.iter().enumerate(){schedule.push((i,nth==0));}
            }
            let mut gaps=self.k;
            for locked in 0..=schedule.len(){
                if locked!=0{
                    let (pos,first)=schedule[locked-1];
                    bits[pos]=b'1';
                    if first {gaps-=1;}
                }else if veto{continue;}
                let free=self.n-locked;
                let max_p=if usable{free}else{self.n};
                let new_floor=gaps.saturating_sub(free);
                for (code,slot) in found.iter_mut().enumerate(){
                    if slot.is_some()||code&1!=usize::from(veto){continue;}
                    // Each requested bit cuts an integer interval. The last
                    // one tests the sum against a lower or upper bound.
                    let (p_lo,p_hi)=if code&4==0{(b,max_p)}
                        else if b>0{(0,max_p.min(b-1))}else{continue};
                    let (a_lo,a_hi)=if code&2==0{(new_floor,self.k)}
                        else if new_floor>0{(0,new_floor-1)}else{continue};
                    if p_lo>p_hi||a_lo>a_hi{continue;}
                    let p=if code&8==0{p_lo.max(self.m.saturating_sub(a_hi))}else{p_lo};
                    let a=if code&8==0{a_lo.max(self.m.saturating_sub(p))}else{a_lo};
                    if p>p_hi||a>a_hi||((p+a<self.m)!=(code&8!=0)){continue;}
                    let mask=if bits.is_empty(){"-"}else{std::str::from_utf8(&bits).unwrap()};
                    *slot=Some(format!("{code}:{p}:{a}:{mask}"));
                }
            }
        }
        found
    }
}
fn answer(line:&str)->Option<String>{
    if !line.is_ascii()||line.len()>65536{return None;}
    let mut q=line.split_ascii_whitespace();
    if q.next()? != "cover" {return None;}
    let k=number(q.next()?)?;if k>4096{return None;}
    let usable=match q.next()?{"advertised"=>false,"usable"=>true,_=>return None};
    let cells=q.next()?;
    let data=if cells=="-"{vec![]}else{
        cells.split(',').map(|x|number(x).filter(|&v|v<=k+1)).collect::<Option<Vec<_>>>()?
    };
    if data.len()>4096||q.next().is_some(){return None;}
    let sheet=File::new(k,&data);
    let found=sheet.targets(usable);
    let complete=found.iter().flatten().count()==15;
    assert!(found[6].is_none());
    let probes=found[2].is_some()&&found[7].is_some()&&found[9].is_some();
    assert_eq!(complete,probes);
    if !usable{
        assert_eq!(complete,found[7].is_some()&&found[9].is_some());
        let b=sheet.bad.len();
        assert_eq!(complete,b>=2&&sheet.m>b&&sheet.n+sheet.m>=k+b+2);
    }
    let list=found.into_iter().flatten().collect::<Vec<_>>().join(" ");
    Some(format!("{} {list}",if complete{"complete"}else{"partial"}))
}

fn main(){
    for row in io::stdin().lock().lines(){
        let Ok(s)=row else{break;};
        println!("{}",answer(&s).as_deref().unwrap_or("invalid"));
    }
}

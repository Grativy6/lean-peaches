//! Shortest positive multiplicity gives a closed-form test for warning coverage.
//! A witness changes synthetic locks and allowances only.
use std::io::{self,BufRead};

fn number(s:&str)->Option<usize>{
    let n=s.parse::<usize>().ok()?;
    (n.to_string()==s).then_some(n)
}
struct File{
    w:Vec<usize>,k:usize,b:usize,m:usize,rare:Option<(usize,usize)>
}
impl File{
    fn new(k:usize,w:Vec<usize>)->Self{
        let mut count=vec![0usize;k+2];
        for &x in &w{count[x]+=1;}
        let b=count[0];
        let m=count[1..=k].iter().filter(|&&n|n==0).count();
        let rare=(1..=k).filter(|&x|count[x]>0).min_by_key(|&x|count[x]).map(|x|(x,count[x]));
        Self{w,k,b,m,rare}
    }
    fn band(&self,z:usize)->Option<(usize,usize)>{
        let (_,c)=self.rare?;
        let (low,high)=if z==2{(c+self.b,self.m.min(self.w.len()))}
            else{(c,self.m.min(self.b.saturating_sub(1)))};
        (low<=high).then_some((low,high))
    }
    fn describe(&self)->String{
        let range=|z|self.band(z).map_or("-".to_string(),|(l,h)|format!("{l}..{h}"));
        let x=self.rare.map_or("-".to_string(),|(x,c)|format!("{x}:{c}"));
        let spare=self.w.len()-self.b-(self.k-self.m);
        let nine=self.b>0 && self.m>self.b && spare>=2;
        let full=nine && self.band(2).is_some() && self.band(7).is_some();
        format!("bad {} missing {} spare {spare} rare {x} two {} seven {} nine {} full {}",
                self.b,self.m,range(2),range(7),nine as u8,full as u8)
    }
    fn test(&self,z:usize,p:usize,a:usize)->String{
        let Some((floor,top))=self.band(z) else{return "absent".into();};
        let first=floor.max(self.m.saturating_sub(a));
        let last=top.min(p);
        if first>last{return "over".into();}
        let (x,_)=self.rare.unwrap();
        let mut locks=self.w.iter().map(|&label|label!=x&&(z==7||label!=0)).collect::<Vec<_>>();
        let mut left=first-floor;
        for pin in &mut locks{
            if left==0{break;}
            if *pin{*pin=false;left-=1;}
        }
        assert_eq!(left,0);
        let mask=locks.iter().map(|&b|if b{'1'}else{'0'}).collect::<String>();
        format!("fits {first}..{last} first {first} {} {mask}",self.m-first)
    }
}
fn answer(line:&str)->Option<String>{
    if !line.is_ascii()||line.len()>65536{return None;}
    let mut q=line.split_ascii_whitespace();
    let cmd=q.next()?;
    let k=number(q.next()?)?;
    if k>4096{return None;}
    let opt=match cmd{
        "profile"=>None,
        "test"=>{
            let z=number(q.next()?)?;
            let p=number(q.next()?)?;
            let a=number(q.next()?)?;
            if !matches!(z,2|7)||p>4096||a>4096{return None;}
            Some((z,p,a))
        },
        _=>return None,
    };
    let items=q.next()?;
    if q.next().is_some(){return None;}
    let w=if items=="-"{vec![]}else{
        items.split(',').map(|x|number(x).filter(|&j|j<=k+1)).collect::<Option<Vec<_>>>()?
    };
    if w.len()>4096{return None;}
    let data=File::new(k,w);
    Some(match opt{
        None=>data.describe(),
        Some((z,p,a))=>data.test(z,p,a),
    })
}
fn main(){
    for row in io::stdin().lock().lines(){
        let Ok(s)=row else{break;};
        println!("{}",answer(&s).as_deref().unwrap_or("invalid"));
    }
}

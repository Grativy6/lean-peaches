//! Which matching rows must be present for a first interaction?
//! No search through the 2^k possible subbatches or the full rule book.
use std::io::{self,BufRead};

fn number(s:&str)->Option<usize>{
    let n=s.parse::<usize>().ok()?;
    (n.to_string()==s).then_some(n)
}
fn names(v:&[usize])->String{
    if v.is_empty(){"-".to_string()}else{v.iter().map(usize::to_string).collect::<Vec<_>>().join(",")}
}
fn positions(m:usize,s:usize)->impl Iterator<Item=usize>{
    (0..m).map(|x|1<<x).filter(move|b|s&b!=0)
}
fn inspect(m:usize,lines:&[usize],rows:&[usize],outline:bool)->String{
    let k=lines.len();
    if k<2{return "few".to_string();}
    for (i,&a) in lines.iter().enumerate(){
        for (j,&b) in lines.iter().enumerate(){
            if i!=j&&a&b==a{return format!("redundant {} {}",i+1,j+1);}
        }
    }
    let area=lines.iter().fold(0,|a,s|a|s);
    let gaps=lines.iter().map(|&s|s^area).collect::<Vec<_>>();
    for i in 0..k{
        for j in i+1..k{
            let overlap=gaps[i]&gaps[j];
            if overlap!=0{return format!("overlap {} {} {overlap}",i+1,j+1);}
        }
    }
    let common=lines.iter().fold(area,|a,s|a&s);
    let mut needed=positions(m,common).collect::<Vec<_>>();
    for (i,&x) in gaps.iter().enumerate(){
        for &y in &gaps[i+1..]{
            for a in positions(m,x){
                for b in positions(m,y){needed.push(a|b);}
            }
        }
    }
    needed.sort_unstable();
    let floor=k*(k-1)/2;
    assert!(needed.len()>=floor && k<=m);
    let mut out=format!("area {area} shared {common} gaps {} floor {floor} need {} rows {}",names(&gaps),needed.len(),names(&needed));
    if outline{return out;}
    let mut bad=Vec::new();
    let mut found=vec![0;needed.len()];
    for (j,&r) in rows.iter().enumerate(){
        let q=r&area;
        if let Ok(i)=needed.binary_search(&q){
            if found[i]==0{found[i]=j+1;}
        }else if !needed.iter().any(|&s|q&s==s){bad.push(j+1);}
    }
    let missing=needed.iter().zip(&found).filter_map(|(&s,&i)|(i==0).then_some(s)).collect::<Vec<_>>();
    let status=match (missing.is_empty(),bad.is_empty()){
        (true,true)=>"fits",(false,true)=>"missing",(true,false)=>"conflict",(false,false)=>"both"
    };
    out.push_str(&format!(" {status} index {} missing {} conflict {}",names(&found),names(&missing),names(&bad)));
    out
}
fn answer(line:&str)->Option<String>{
    if !line.is_ascii()||line.len()>8192{return None;}
    let mut parts=line.split_ascii_whitespace();
    let what=parts.next()?;
    if what!="plan"&&what!="audit"{return None;}
    let m=number(parts.next()?)?;
    if m>17{return None;}
    let parse=|v:&str|number(v).filter(|&n|n<(1<<m));
    let csv=parts.next()?;
    let lines=if csv=="-"{Vec::new()}else{csv.split(',').map(parse).collect::<Option<Vec<_>>>()?};
    let rows=parts.map(parse).collect::<Option<Vec<_>>>()?;
    if lines.len()>63||rows.len()>320||(what=="plan"&&!rows.is_empty()){return None;}
    Some(inspect(m,&lines,&rows,what=="plan"))
}
fn main(){
    for row in io::stdin().lock().lines(){
        let Ok(s)=row else{break;};
        println!("{}",answer(&s).as_deref().unwrap_or("invalid"));
    }
}

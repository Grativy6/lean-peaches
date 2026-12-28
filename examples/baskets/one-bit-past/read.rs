//! One bit past the stop. Decimal sizes for quotes, explicit binary words for audits.
//! Each semicolon-delimited group corresponds to one nonempty total.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};

fn number(s:&str,max:u64)->Option<u64>{
    if s.is_empty() || s.len()>7 || (s.len()>1 && s.starts_with('0')) ||
       !s.bytes().all(|c|c.is_ascii_digit()) {return None;}
    s.parse::<u64>().ok().filter(|&x|x<=max)
}

fn pairs(m:u64)->u128 { (m as u128)*(m.saturating_sub(1) as u128)/2 }
fn csv(xs:&[u128])->String {xs.iter().map(|v|v.to_string()).collect::<Vec<_>>().join(",")}

fn price(c:&[u64],h:u64,s:u64)->String {
    let mut need=0u64;
    let mut exposed=Vec::new();
    let mut whole=0u128;
    for &v in c {
        let (q,r)=(v/s,v%s);
        need+=q+u64::from(r!=0);
        exposed.push(pairs(v)-(q as u128)*pairs(s)-pairs(r));
        whole+=pairs(v);
    }
    if need>h {return format!("over {need} {h}");}
    let loss:u128=exposed.iter().sum();
    format!("fit {need} {loss} {whole} {}",csv(&exposed))
}

fn read(groups:&str,b:u64,k:u64)->Option<String> {
    let raw: Vec<_>=groups.split(';').collect();
    if raw.len()>128 {return None;}
    let mut words=BTreeSet::new();
    let mut owners=BTreeMap::new();
    let mut loads:Vec<BTreeMap<u64,u64>>=Vec::new();
    let mut duplicate=false;
    let mut mixed=false;
    let mut total=0;
    let mut counts=Vec::new();
    for (i,request) in raw.iter().enumerate(){
        let mut row=BTreeMap::new();
        let mut mass=0;
        for token in request.split(','){
            let x=if b==0 && token=="-" {0} else {
                if token.len()!=b as usize || !token.bytes().all(|c|matches!(c,b'0'|b'1')) {return None;}
                u64::from_str_radix(token,2).ok()?
            };
            total+=1;
            if total>4096{return None;}
            mass+=1;
            if !words.insert(x){duplicate=true;}
            let head=x>>(b-k);
            if *owners.entry(head).or_insert(i)!=i {mixed=true;}
            *row.entry(head).or_insert(0)+=1;
        }
        loads.push(row);
        counts.push(mass);
    }
    if duplicate {return Some("duplicate".to_owned());}
    if mixed {return Some("mixed".to_owned());}
    let loss:Vec<u128>=counts.iter().zip(&loads).map(|(&n,row)| {
        pairs(n)-row.values().map(|&x|pairs(x)).sum::<u128>()
    }).collect();
    let best=price(&counts,1<<k,1<<(b-k));
    let observed:u128=loss.iter().sum();
    Some(format!("audit {} {observed} {} {best}",owners.len(),csv(&loss)))
}

fn answer(line:&str)->Option<String>{
    if line.len()>262144 || !line.bytes().all(|b|(32..=126).contains(&b)){return None;}
    let f:Vec<_>=line.split_whitespace().collect();
    if f.len()!=4{return None;}
    let b=number(f[1],60)?;
    let k=number(f[2],b)?;
    match f[0]{
        "read"=>read(f[3],b,k),
        "price"=>{
            let c:Vec<_>=f[3].split(',').map(|v|number(v,1_000_000)).collect::<Option<_>>()?;
            if c.len()>128 || c.contains(&0){return None;}
            Some(price(&c,1<<k,1<<(b-k)))
        }
        _=>None
    }
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().split(b'\n') {
        let line=line?;
        let trimmed=line.strip_suffix(b"\r").unwrap_or(&line);
        let s=std::str::from_utf8(trimmed).ok().and_then(answer);
        println!("{}",s.as_deref().unwrap_or("invalid"));
    }
    Ok(())
}

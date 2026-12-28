//! Two more reviewers. Plain ASCII requests: audit 6 7,2,6,2,6 1,4,6,3,4,4,1
use std::io::{self, BufRead};

fn row(s: &str) -> Option<Vec<u64>> {
    if s.is_empty() { return None; }
    s.split(',').map(|v| {
        if v.len() > 7 || v.len()>1 && v.starts_with('0') || !v.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        v.parse::<u64>().ok().filter(|&n| n<=1_000_000)
    }).collect()
}

fn show(v: &[u64]) -> String {
    v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

// A cheapest set of groups meeting every neighboring pair. Ties skip the later endpoint.
fn cover(r: &[u64]) -> Vec<u64> {
    let mut pay = vec![r[0]];
    let mut skip = vec![0];
    for i in 1..r.len() {
        pay.push(r[i] + pay[i-1].min(skip[i-1]));
        skip.push(pay[i-1]);
    }
    let mut bills = vec![0; r.len()];
    let mut required = false;
    for i in (0..r.len()).rev() {
        let paid = required || pay[i] < skip[i];
        if paid { bills[i]=r[i]; }
        required = !paid;
    }
    bills
}

fn audit(k: u64, a: &[u64], b: &[u64]) -> String {
    let n = a.len();
    let mass = a.iter().sum::<u64>();
    let new = b.iter().sum::<u64>();
    if mass != new { return format!("total {mass} {new}"); }
    let (mut lo,mut hi,mut seen) = (0,0,0);
    for (i,&value) in b.iter().enumerate() {
        if i<n { hi+=a[i]; }
        if i>=2 { lo+=a[i-2]; }
        seen+=value;
        if seen<lo { return format!("below {i} {}",lo-seen); }
        if seen>hi { return format!("above {i} {}",seen-hi); }
    }
    // Work left to right. Fill the earliest still-open destination first.
    let mut need = b.to_vec();
    let mut stay = Vec::new();
    let mut single = Vec::new();
    let mut base = Vec::new();
    for (i,&row) in a.iter().enumerate() {
        let s=row.min(need[i]);
        need[i]-=s;
        let t=(row-s).min(need[i+1]);
        need[i+1]-=t;
        let d=row-s-t;
        need[i+2]-=d;
        stay.push(s);single.push(t);base.push(d);
    }
    assert!(need.iter().all(|&x| x==0));
    let mut peak=vec![0;n];
    let mut window=base.clone();
    let mut spare=single[0];
    for i in 0..n-1 {
        window[i]+=single[i].min(single[i+1]);
        peak[i]=spare.min(single[i+1]);
        spare=single[i+1]-peak[i];
    }
    let bills=cover(&single);
    let extra=peak.iter().sum::<u64>();
    assert_eq!(bills.iter().sum::<u64>(),extra);
    let low=base.iter().sum::<u64>();
    let high=low+extra;
    let mut out=format!("fits {low} {high} {} {} {} {} {}",show(&base),show(&single),
                        show(&peak),show(&bills),show(&window));
    if k<low { out.push_str(" low"); }
    else if k>high { out.push_str(" high"); }
    else {
        let mut left=k-low;
        let mut twice=base;
        for i in 0..n-1 {
            let t=left.min(peak[i]);
            left-=t;
            single[i]-=t;single[i+1]-=t;
            twice[i]+=t;stay[i+1]+=t;
        }
        assert_eq!(left,0);
        out.push_str(&format!(" yes {} {} {}",show(&stay),show(&single),show(&twice)));
    }
    out
}

fn answer(line: &str) -> Option<String> {
    if line.len()>2048 || !line.bytes().all(|b| (32..=126).contains(&b)) { return None; }
    let mut fields=line.split_whitespace();
    if fields.next() != Some("audit") { return None; }
    let target=fields.next()?;
    if target.len()>8 || target.len()>1 && target.starts_with('0') ||
       !target.bytes().all(|x| x.is_ascii_digit()) { return None; }
    let k=target.parse::<u64>().ok().filter(|&v|v<=65_000_000)?;
    let a=row(fields.next()?)?;
    let b=row(fields.next()?)?;
    if fields.next().is_some() || a.len()>65 || b.len()!=a.len()+2 { return None; }
    Some(audit(k,&a,&b))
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

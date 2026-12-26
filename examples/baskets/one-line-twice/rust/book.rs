//! Query a checklist in factored form. Quote 1 is broad.
//! Input block numbers and quote positions start at 1. Rule IDs start at 0.
use std::io::{self, BufRead};

fn natural(s: &str) -> Option<usize> {
    let v = s.parse::<usize>().ok()?;
    (s == v.to_string()).then_some(v)
}

fn vector(s: &str, limit: usize) -> Option<Vec<usize>> {
    if s == "-" { return Some(Vec::new()); }
    s.split(',').map(|w| natural(w)?.checked_sub(1).filter(|&i| i < limit)).collect()
}

fn names(seq: &[usize]) -> String {
    seq.iter().map(|i| (i+1).to_string()).collect::<Vec<_>>().join(",")
}

// Little-endian base ten. Multipliers and divisors never exceed 319.
// A decimal digit times 319 plus carry is small enough for usize.
#[derive(Clone)]
struct Decimal(Vec<usize>);

impl Decimal {
    fn read(s: &str) -> Option<Self> {
        if s.is_empty() || s.len()>64 || (s.starts_with('0') && s!="0") { return None; }
        if !s.bytes().all(|c| c.is_ascii_digit()) { return None; }
        Some(Self(s.bytes().rev().map(|x| (x-b'0') as usize).collect()))
    }
    fn text(&self) -> String {
        self.0.iter().rev().map(|d| (b'0'+*d as u8) as char).collect()
    }
    fn trim(&mut self) {
        while self.0.len()>1 && self.0.last()==Some(&0) { self.0.pop(); }
    }
    fn push(&mut self, base: usize, mut carry: usize) {
        for d in &mut self.0 {
            let z = *d*base+carry;
            *d = z%10;
            carry = z/10;
        }
        while carry>0 {
            self.0.push(carry%10);
            carry /= 10;
        }
        self.trim();
    }
    fn take(&mut self, base: usize) -> Option<usize> {
        if base==0 { return None; }
        let mut r = 0;
        for d in self.0.iter_mut().rev() {
            let z = r*10+*d;
            *d = z/base;
            r = z%base;
        }
        self.trim();
        Some(r)
    }
}

struct Book(Vec<Vec<usize>>);

impl Book {
    fn total(&self) -> String {
        let mut v = Decimal(vec![1]);
        for group in &self.0 { v.push(group.len(),0); }
        v.text()
    }
    fn at(&self, number: &str) -> Option<Vec<usize>> {
        let mut v = Decimal::read(number)?;
        let mut row = Vec::with_capacity(self.0.len());
        for group in self.0.iter().rev() {
            row.push(group[v.take(group.len())?]);
        }
        if v.0 != [0] { return None; }
        row.reverse();
        Some(row)
    }
    fn rank(&self, row: &[usize]) -> Option<String> {
        if row.len()!=self.0.len() { return None; }
        let mut v = Decimal(vec![0]);
        for (group,j) in self.0.iter().zip(row) {
            v.push(group.len(), group.binary_search(j).ok()?);
        }
        Some(v.text())
    }
    fn after(&self, m: usize, s: &str) -> Option<Self> {
        let mut when = vec![m;m];
        let order = vector(s,m)?;
        if order.len()!=m { return None; }
        for (i,j) in order.into_iter().enumerate() {
            if when[j]!=m { return None; }
            when[j]=i;
        }
        Some(Self(self.0.iter().map(|g|
            g.iter().copied().filter(|&j| when[0]<when[j]).collect()).collect()))
    }
}

fn count(t: usize, k: usize) -> usize {
    (0..k.min(t)).fold(1, |c,j| c*(t-j)/(j+1))
}

fn line(text: &str) -> Option<String> {
    if !text.is_ascii() || text.len()>32768 { return None; }
    let mut fields = text.split_ascii_whitespace();
    let mode = fields.next()?;
    let t = natural(fields.next()?)?;
    let k = natural(fields.next()?)?;
    if t>17 || k>17 { return None; }
    let n = count(t,k);
    if n>320 { return None; }
    let owner = vector(fields.next()?,n)?;
    let m = owner.len()+1;
    if m>320 { return None; }
    let mut all = Book(vec![vec![];n]);
    for (j,&b) in owner.iter().enumerate() { all.0[b].push(j+1); }
    let arg = fields.next()?;
    let ans = match mode {
        "review" => {
            let late = all.after(m,arg)?;
            let outcome = if let Some(b) = late.0.iter().position(|g| g.is_empty()) {
                format!("clear {}",b+1)
            } else {
                let row = late.at("0")?;
                format!("first {} {}",all.rank(&row)?,names(&row))
            };
            format!("total {} missed {} {outcome}",all.total(),late.total())
        }
        "missed" => {
            let late = all.after(m,arg)?;
            let number = fields.next()?;
            let row = late.at(number)?;
            format!("global {} members {}",all.rank(&row)?,names(&row))
        }
        "page" => {
            let row = all.at(arg)?;
            let mut order: Vec<_> = (1..m).filter(|j| !row.contains(j)).collect();
            order.push(0);
            let mut rest = row.clone();
            rest.sort_unstable();
            order.extend(rest);
            format!("members {} only {}",names(&row),names(&order))
        }
        "rank" => {
            let mut row = vector(arg,m)?;
            if row.contains(&0) { return None; }
            row.sort_unstable_by_key(|&j| owner[j-1]);
            format!("global {}",all.rank(&row)?)
        }
        _ => return None,
    };
    if fields.next().is_some() { None } else { Some(ans) }
}

fn main() {
    for record in io::stdin().lock().lines() {
        let Ok(s) = record else { break };
        println!("{}",line(&s).as_deref().unwrap_or("invalid"));
    }
}

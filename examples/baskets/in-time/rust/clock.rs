//! Inspect a receipt without replaying the removals, or issue one by replay.
//! Quote IDs and card IDs start at 1. Zero means the quote was omitted.
use std::io::{self, BufRead};

fn num(s: &str) -> Option<usize> {
    let n = s.parse::<usize>().ok()?;
    (n.to_string() == s).then_some(n)
}
fn bit(i: usize) -> u64 { 1u64 << i }
fn encoded(v: &[usize]) -> String {
    if v.is_empty() { return "-".to_owned(); }
    v.iter().map(usize::to_string).collect::<Vec<_>>().join(",")
}
struct Case {
    rows: Vec<usize>,
    order: Vec<usize>,
    cards: Vec<usize>,
    hits: Vec<u64>,
    cap: usize,
}

impl Case {
    // Project a full test onto the visible matches of its own quote.
    fn rivals(&self, i: usize, b: usize) -> u64 {
        self.hits[self.cards[b] & !self.rows[i]] & !bit(i)
    }
    fn reason(&self, i: usize, live: u64) -> Option<usize> {
        (0..self.cards.len()).find(|&b| self.rivals(i, b) & live == 0)
    }
    fn issue(&self) -> String {
        let mut alive = self.order.iter().fold(0, |s, &j| s|bit(j));
        let mut ticket = vec![0;self.rows.len()];
        for &i in &self.order {
            match self.reason(i, alive) {
                Some(b) => ticket[i] = b+1,
                None => alive &= !bit(i),
            }
        }
        encoded(&ticket)
    }
    fn audit(&self, text: &str) -> Option<String> {
        let n = self.rows.len();
        let mut kept = 0u64;
        let mut proposed = vec![];
        if text != "-" {
            for s in text.split(',') {
                if proposed.len() >= n { return None; }
                let id = if s == "*" { None } else { Some(num(s)?) };
                if id.is_some_and(|b| b > self.cards.len()) { return None; }
                if id != Some(0) { kept |= bit(proposed.len()); }
                proposed.push(id);
            }
        }
        if proposed.len() != n { return None; }
        // A lost match is already a terminal-list failure. No order can fix it.
        if let Some((v,_)) = self.hits.iter().enumerate()
            .filter(|(v,h)| v.count_ones() as usize <= self.cap && **h != 0 && **h & kept == 0)
            .min_by_key(|(v,_)| (v.count_ones(),*v)) {
            return Some(format!("lost {v}"))
        }
        let mut rank = vec![0;n];
        for (k, &i) in self.order.iter().enumerate() { rank[i] = k; }
        let mut chosen = vec![0;n];
        let mut late = vec![0;n];
        let mut early = None;
        for i in 0..n {
            if kept & bit(i) == 0 { continue; }
            for j in 0..n {
                if rank[i] < rank[j] { late[i] |= bit(j); }
            }
            if let Some(b) = self.reason(i, kept | late[i]) {
                chosen[i] = b+1;
            } else if self.reason(i, kept).is_none() {
                return Some(format!("extra {}",i+1))
            } else if early.is_none() {
                early = Some(i+1);
            }
        }
        if let Some(i) = early { return Some(format!("early {i}")); }
        // Validate offered cards only after establishing feasibility of the list.
        let mut resolved=chosen.clone();
        for (i, value) in proposed.into_iter().enumerate() {
            if let Some(id) = value {
                if id == 0 { continue; }
                let other = self.rivals(i,id-1);
                for (label,compete) in [("shared",kept),("late",late[i])] {
                    let overlap = other & compete;
                    if overlap != 0 {
                        let j = overlap.trailing_zeros()+1;
                        return Some(format!("{label} {} {j} | {}",i+1,encoded(&chosen)))
                    }
                }
                resolved[i]=id;
            }
        }
        Some(format!("ok {}",encoded(&resolved)))
    }
}
fn run(input: &str) -> Option<String> {
    let mut xs=input.split_ascii_whitespace();
    let mode=xs.next()?;
    let t=num(xs.next()?)?;
    let cap=num(xs.next()?)?;
    if t>17 || cap>17 { return None; }
    let seq=xs.next()?;
    let ticket=match mode { "issue"=>None, "audit"=>Some(xs.next()?), _=>return None };
    let mut rows=vec![];
    for s in xs {
        if rows.len()>=64 { return None; }
        let mut mask=0;
        if t==0 { if s!="-" { return None; } }
        else {
            if s.len()!=t { return None; }
            for (i,b) in s.bytes().enumerate() {
                match b { b'0'=>(), b'1'=>mask |= 1<<i, _=>return None }
            }
        }
        rows.push(mask);
    }
    let mut order=vec![];
    if seq!="-" {
        for z in seq.split(',') {
            let i=num(z)?.checked_sub(1)?;
            if i>=rows.len() || order.contains(&i) { return None; }
            order.push(i);
        }
    }
    if order.len()!=rows.len() { return None; }
    // Propagate the quotes accepting each subset, starting at all their matches.
    let width=1usize<<t;
    let mut hits=vec![0u64;width];
    for (j,&row) in rows.iter().enumerate() { hits[width-1-row] |= bit(j); }
    for x in 0..t {
        let b=1usize<<x;
        for v in 0..width {
            if v&b==0 { hits[v]|=hits[v|b]; }
        }
    }
    let cards=(0..width).filter(|v| v.count_ones() as usize==cap.min(t)).collect();
    let case=Case{rows,order,cards,hits,cap};
    match ticket { None=>Some(case.issue()), Some(text)=>case.audit(text) }
}
fn main() {
    for line in io::stdin().lock().lines() {
        println!("{}",run(&line.unwrap()).as_deref().unwrap_or("invalid"))
    }
}

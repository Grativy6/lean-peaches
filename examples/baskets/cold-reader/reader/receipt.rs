//! Read the synthetic B01 tickets in a tab-separated stream. No side channel for
//! a hidden execution ID. The independent log and MOVE fields extend the filing rule.
use std::io::{self, BufRead};

fn fail() -> ! { eprintln!("invalid B01 pilot record"); std::process::exit(2) }
fn show(values: &mut [String]) -> String {
    values.sort_unstable();
    if values.is_empty() { "-".into() } else { values.join(",") }
}

fn main() {
    let stdin = io::stdin();
    for line in stdin.lock().lines() {
        let input = line.unwrap_or_else(|_| fail());
        let mut words = input.split('\t');
        let mut next = || words.next().filter(|v| !v.is_empty()).unwrap_or_else(|| fail());
        let key = next(); let id = next(); let scope = next();
        let score_a = next(); let score_b = next(); let path = next();
        let trail = match path { "incomplete" => 0, "shared" => 1, "separate" => 2, _ => fail() };
        let mut rs = vec![]; let mut ls = vec![];
        let mut flags: usize = 0;
        let mut actual = "UNKNOWN";
        let mut seen = std::collections::HashSet::new();
        for v in words {
            let mut fields = v.split('@');
            let (Some(label), Some(stamp), Some(payload), None) =
                (fields.next(), fields.next(), fields.next(), fields.next()) else { fail() };
            if !seen.insert(label) || label.len()!=4 || !label.as_bytes()[1..].iter().all(u8::is_ascii_digit) { fail() }
            if stamp!=scope { continue; }
            match label.as_bytes()[0] {
                b'D' => (),
                b'R' => {
                    flags |= match payload { "SAME" => 2, "DIFFERENT" => 1, _ => fail() };
                    rs.push(label.to_string());
                }
                b'L' => {
                    if !ls.is_empty(){fail()}
                    let v: Vec<_> = payload.split_whitespace().collect();
                    if v.len()!=2 { fail() }
                    actual = if v[0]==v[1] { "ONE" } else { "TWO" };
                    ls.push(label.to_string());
                }
                _ => fail(),
            }
        }
        // Index by equal scores, trail and the two accepted flags.
        let table = [
            [["NO";4];3],
            [["OPEN","OPEN","NO","OPEN"], ["NO";4], ["OPEN","YES","NO","OPEN"]]
        ];
        let file = table[(score_a==score_b) as usize][trail][flags];
        // Treat the trusted observation as a set of possible worlds.
        let log = match actual { "ONE"=>2, "TWO"=>1, _=>3 };
        let action = match (flags,log,file) {
            (3,_,_)|(1,2,_)|(2,1,_)=>"DISPUTE",
            (_,3,_)|(_,_,"OPEN")=>"REQUEST",
            (_,1,"YES")=>"RELEASE",
            _=>"HOLD",
        };
        println!("{key} {id} {file} {actual} {action} {} {}", show(&mut rs),show(&mut ls));
    }
}

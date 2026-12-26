//! Simulate a publicly displayed example and a public filename.
//! Every provided ID is synthetic. None of this is an upload or file writer.
use std::io::{self, BufRead};

fn display(n:usize, x:usize, branch:usize, mode:&str) -> Option<String> {
    if !(2..=1024).contains(&n) || x>=n || branch>1 { return None; }
    let (example, label) = match mode {
        "fixed" => (if x<n/2 {n/2} else {0},"example.txt"),
        "hidden" | "file" => {
            let spare=if x==branch {1-branch} else {branch};
            let name=if mode=="hidden" { "example.txt" }
                     else if branch==0 {"method-A.txt"} else {"method-B.txt"};
            (spare,name)
        }
        _=>return None
    };
    assert!(example!=x && example<n);
    Some(format!("{example} {label}"))
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let line=line?;
        let p:Vec<_>=line.split_ascii_whitespace().collect();
        let reply=match p.as_slice() {
            [mode,n,x,b]=> match (n.parse(),x.parse(),b.parse()) {
                (Ok(n),Ok(x),Ok(b))=>display(n,x,b,mode),
                _=>None
            },
            _=>None
        };
        println!("{}",reply.unwrap_or_else(|| "invalid".to_owned()));
    }
    Ok(())
}

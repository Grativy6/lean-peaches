//! This is a reader for a frozen catalog. Each line of stdin is a request.
//! "read 1110020 DeskLaw 2" asks which owner the printed code selects.
//! "audit 1110020" reports ambiguity in the entire codebook.
//! Labels 0..9 only in this executable. Use the same module order as index.json.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};

const OWNERS: [&str; 7] = ["RunNames","LaterOffer","Printer","Quota","Lamp","Palette","LastSpent"];
type Catalog = BTreeMap<&'static str,BTreeSet<usize>>;

fn table() -> Catalog {
    let mut t = Catalog::new();
    for row in include_str!("../common/census/appearances.tsv").lines() {
        let cells: Vec<&str> = row.split('\t').collect();
        assert_eq!(cells.len(), 3);
        let index = OWNERS.iter().position(|x| *x == cells[1]).expect("unknown module");
        t.entry(cells[2]).or_default().insert(index);
    }
    t
}

fn read(req: &str, catalog: &Catalog) -> String {
    let mut args = req.split_ascii_whitespace();
    let op = args.next();
    let code = args.next().unwrap_or_default().as_bytes();
    if code.len()!=OWNERS.len() || !code.iter().all(u8::is_ascii_digit) {
        return "invalid".into();
    }
    match op {
        Some("audit") if args.next().is_none() => {
            let mut ambiguous=0;
            for owners in catalog.values().filter(|ids| ids.len()>1) {
                let mut used=0u16;
                for &o in owners {
                    let bit = 1u16 << (code[o]-b'0');
                    if used & bit != 0 {
                        ambiguous+=1;
                        break;
                    }
                    used|=bit;
                }
            }
            format!("ambiguous-names {ambiguous}")
        }
        Some("read") => {
            let (Some(key),Some(label),None) = (args.next(),args.next(),args.next())
                else { return "invalid".into(); };
            if label.len()!=1 || !label.as_bytes()[0].is_ascii_digit() {
                return "invalid".into();
            }
            let mut choices=catalog.get(key).into_iter().flatten()
                .filter(|&&o| code[o]==label.as_bytes()[0]);
            match (choices.next(),choices.next()) {
                (None,_)=>"unknown".into(),
                (Some(&o),None)=>format!("{}.{}",OWNERS[o],key),
                (Some(_),Some(_))=>"ambiguous".into()
            }
        }
        _ => "invalid".into()
    }
}

fn main() -> io::Result<()> {
    let t=table();
    for line in io::stdin().lock().lines() { println!("{}",read(&line?,&t)); }
    Ok(())
}

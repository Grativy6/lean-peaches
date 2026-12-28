//! Check declaration addresses, then price a handoff that lost its module.
//! Rust 2021, standard library only. Run from the root via check.py.
use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::io::{self, Read};
use std::path::{Component, Path};

type Lines = Vec<String>;

fn lines<'a>(cache: &'a mut HashMap<String, Lines>, key: &str) -> &'a Lines {
    let path = Path::new(key);
    assert!(path.starts_with("examples"));
    assert!(path.components().all(|x| matches!(x, Component::Normal(_))));
    assert!(path.canonicalize().unwrap().starts_with(std::env::current_dir().unwrap()));
    cache.entry(key.to_owned()).or_insert_with(|| {
        fs::read_to_string(path).unwrap().lines().map(str::to_owned).collect()
    })
}

fn pos(n: &str) -> usize { n.parse::<usize>().unwrap().checked_sub(1).unwrap() }

fn main() -> io::Result<()> {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input)?;
    let mut cache = HashMap::new();
    let mut names = BTreeSet::new();
    let mut rows = Vec::new();
    for row in input.lines() {
        let fields = row.split('\t').collect::<Vec<_>>();
        let &[kit, full, relation, key, lean, li, rocq, ri, terms, ti] =
            fields.as_slice() else { panic!("bad fields") };
        assert!(names.insert(full) && !kit.is_empty());
        let (module, name) = full.split_once('.').expect("qualified name");
        let ts = lines(&mut cache, terms);
        let i = pos(ti);
        let marker = format!("@@ {key}");
        assert!(ts[i] == marker || ts[i].starts_with(&(marker + " : ")));
        let mut content: &[String] = &ts[i+1..];
        if let Some(n) = content.iter().position(|s| s.starts_with("@@ ")) {
            content = &content[..n];
        }
        while content.last().is_some_and(String::is_empty) {
            content = &content[..content.len()-1];
        }
        let expr = content.to_owned();
        assert!(!expr.is_empty());
        if relation == "name" {
            assert!(expr.len() == 1 && expr[0] == full);
        } else { assert_eq!(relation, "body"); }
        for (file, at, is_v) in [(lean,li,false),(rocq,ri,true)] {
            let suffix = if is_v {"v"} else {"lean"};
            assert!(file.ends_with(&format!("/{module}.{suffix}")));
            let src = lines(&mut cache, file);
            let declaration = &src[pos(at)];
            let (op, rest) = declaration.split_once(' ').unwrap();
            assert!(if is_v {op=="Theorem" || op=="Lemma"} else {op=="theorem"});
            let id = rest.split(|c:char| !c.is_alphanumeric() && c!='_' && c!='\'').next().unwrap();
            assert_eq!(id, name);
            if relation == "body" {
                let def = if is_v {"Definition"} else {"def"};
                let head = format!("{def} {key} : Prop :=");
                let mut starts = src.iter().enumerate().filter(|(_,s)| **s==head);
                let start = starts.next().expect("definition").0+1;
                assert!(starts.next().is_none());
                assert_eq!(src[start..start+expr.len()], expr);
                if is_v {
                    assert_eq!(src[start+expr.len()], ".");
                    assert_eq!(declaration, &format!("Theorem {name} : {key}."));
                } else {
                    assert!(declaration.starts_with(&format!("theorem {name} : {key} :=")));
                }
            }
        }
        rows.push((name, full));
    }
    assert!(!rows.is_empty());
    // Contiguous equal-name runs in sorted order, independent of the Python grouping.
    rows.sort_unstable();
    let mut i = 0;
    while i < rows.len() {
        let mut end = i + 1;
        while end < rows.len() && rows[end].0 == rows[i].0 { end += 1; }
        let mut capacity=1usize;
        let mut width=0;
        while capacity<end-i {capacity*=2; width+=1;}
        for &(_, full) in &rows[i..end] {
            println!("{}\t{}\t{}", full, end-i, width);
        }
        i=end;
    }
    Ok(())
}

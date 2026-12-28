//! Build columns and enumerate all row orders on every distinct set of columns.
//! One byte per unordered choice, in lexicographic order of inventory indices.
//! High bit means no silent input. Low bits count the column-set stabilizer,
//! or 0 when the columns already collide with row names intact.
use std::collections::BTreeMap;
use std::io::{self,Read,Write};

fn invalid()->! { std::process::exit(2) }

fn table(prefix:&mut Vec<usize>,n:usize,out:&mut Vec<[u32;32]>) {
    if prefix.len()==n {
        let mut action=[0;32];
        for (v,cell) in action.iter_mut().enumerate() {
            let image=prefix.iter().enumerate()
                .fold(0,|m,(j,i)|m | (((v>>i)&1)<<j));
            *cell=1u32<<image;
        }
        out.push(action);return
    }
    for j in 0..n {
        if !prefix.contains(&j) {
            prefix.push(j);table(prefix,n,out);prefix.pop();
        }
    }
}

struct Test {
    n:usize,
    orders:Vec<[u32;32]>,
    memo:BTreeMap<u32,u8>,
    answer:Vec<u8>
}
impl Test {
    fn classify(&mut self,cols:[u32;11]) {
        let mut key=0u32;
        for x in cols { key |= 1<<x }
        let live=if key&1==0 {128} else {0};
        let count=if key.count_ones()!=11 {0} else if let Some(v)=self.memo.get(&key) {*v}
            else {
                let k=self.orders.iter().filter(|t|cols.iter().all(|x| key&t[*x as usize]!=0)).count()as u8;
                assert!((1..=120).contains(&k));self.memo.insert(key,k);k
            };
        self.answer.push(count|live)
    }
    fn extend(&mut self,left:&[u16],k:usize,cols:[u32;11]){
        if k==self.n {self.classify(cols);return}
        let stop=left.len()+1-(self.n-k);
        for j in 0..stop {
            let mut child=cols;
            for (p,m) in child.iter_mut().enumerate(){*m |= u32::from((left[j]>>p)&1)<<k}
            self.extend(&left[j+1..],k+1,child)
        }
    }
}
fn main(){
    let mut s=String::new();
    if io::stdin().take(401).read_to_string(&mut s).is_err()||s.len()>400 {invalid()}
    let mut tokens=s.split_whitespace();
    let n=match tokens.next() {Some("4")=>4,Some("5")=>5,_=>invalid()};
    let mut rows=Vec::new();
    for v in tokens{
        let m=v.parse::<u16>().unwrap_or_else(|_|invalid());
        if m>=2048||m.count_ones()!=5||rows.contains(&m)||m.to_string()!=v {invalid()}
        rows.push(m);
    }
    if rows.len()<n||rows.len()>52 {invalid()}
    let mut job=Test{n,orders:Vec::new(),memo:BTreeMap::new(),answer:Vec::new()};
    table(&mut vec![],n,&mut job.orders);
    job.extend(&rows,0,[0;11]);io::stdout().lock().write_all(&job.answer).unwrap();
}

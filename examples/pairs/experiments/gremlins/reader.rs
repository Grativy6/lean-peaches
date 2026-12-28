// Scan from the right. A '?' is a mask marker on generated pages.
use std::io::{self,Write};
const KEY:&[u8]=b"gremlin";

fn counts(text:&[u8],word:&[u8])->(usize,usize,u64){
    let mut page=vec![b'.'];
    page.extend_from_slice(text);page.push(b'.');
    let width=word.len()+1;
    let mut end=page.len()-1;
    let mut slots=vec![0;page.len()];
    let mut picked=vec![];
    let mut fixed=0;
    for i in (0..page.len().saturating_sub(width)).rev(){
        if i+width>end{continue;}
        let ok=(0..=width).all(|d|{
            let need=if d==0||d==width{b'.'}else{word[d-1]};
            page[i+d]==b'?'||page[i+d]==need
        });
        if !ok{continue;}
        let mut pinned=true;
        for j in i..=i+width{
            if page[j]==b'?'{slots[j]+=1;pinned=false;}
        }
        if pinned{fixed+=1;}
        picked.push(i);
        end=i;
    }
    let high=picked.len();
    let private=slots.contains(&1);
    let joint=picked.iter().any(|&i|slots[i]==2&&slots[i+width]==2);
    assert!(slots.iter().all(|&x|x<=2));
    let mut bits=0;
    for k in fixed..=high{
        let loss=high-k;
        if private||loss%2==0||(joint&&loss>=3){bits|=1u64<<k;}
    }
    (fixed,high,bits)
}
fn print_count(out:&mut impl Write,key:[usize;5],t:&[u8],w:&[u8])->io::Result<()>{
    let (l,h,b)=counts(t,w);
    let [kind,n,idx,code,turn]=key;
    writeln!(out,"{kind} {n} {idx} {code} {turn} {l} {h} {b}")
}

// At each join track cheapest covers according to whether the last
// vertex still needs its right neighbor. Equal costs add their ways.
fn conflicts(n:usize,bits:usize)->(usize,i32,usize){
    let left=bits|(bits<<1);
    let survivors=n-left.count_ones()as usize;
    let mut price=[(0i32,1usize),(1000,0)];
    for j in 0..n-1{
        let mut next=[(1000,0);2];
        for (paid,&(cost,ways))in price.iter().enumerate(){
            if ways==0{continue;}
            for (choose,entry)in next.iter_mut().enumerate(){
                if (paid==0&&choose==0)||(choose==1&&bits&(1<<j)==0){continue;}
                let new=cost+choose as i32;
                if new<entry.0{*entry=(new,ways);}
                else if new==entry.0{entry.1+=ways;}
            }
        }
        price=next;
    }
    let (p,q)=price[1];
    assert_eq!(survivors==0,q!=0);
    (survivors,if q>0{p}else{-1},q)
}

fn digits(mut code:usize,n:usize,alphabet:&[u8])->Vec<u8>{
    let mut text=vec![0;n];
    for c in text.iter_mut().rev(){
        *c=alphabet[code%alphabet.len()];code/=alphabet.len();
    }
    text
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for (idx,w) in [&b"a"[..],b"aa",b"ab"].iter().enumerate(){
        for n in 0..=8{
            for c in 0..1usize<<(2*n){
                print_count(&mut out,[0,n,idx,c,0],&digits(c,n,b"ab.?"),w)?;
            }
        }
    }
    for code in 0..1usize<<15{
        let mut seed=b"gremlin.gremlin".to_vec();
        for (i,ch)in seed.iter_mut().enumerate(){if code>>i&1==1{*ch=b'?';}}
        print_count(&mut out,[1,15,0,code,0],&seed,KEY)?;
    }
    for n in 2..=13{
        for c in 0..1usize<<(n-1){
            let mut row=vec![];
            for j in 0..n{
                row.extend_from_slice(KEY);
                if j+1<n{row.push(if c>>j&1==1{b'?'}else{b'.'});}
            }
            print_count(&mut out,[2,n,0,c,0],&row,KEY)?;
            let (visible,least,ways)=conflicts(n,c);
            writeln!(out,"3 {n} 0 {c} 0 {visible} {least} {ways}")?;
        }
    }
    for start in (0u32..=0x10ffff).step_by(1024){
        let (mut dividers,mut sum,mut ok)=(0,0u64,0);
        if char::from_u32(start).is_none(){continue;}
        for j in start..start+1024{
            let _=char::from_u32(j).unwrap();
            match j{
                109=>ok+=1,
                48..=57|65..=90|95|97..=122=>{},
                _=>{dividers+=1;sum+=j as u64;}
            }
        }
        writeln!(out,"4 {start} 0 0 0 {dividers} {sum} {ok}")?;
    }
    for (idx,(word,seed)) in [(&b"aaa"[..],&b"aaaaaaa"[..]),(b"aba",b"abababa"),(KEY,KEY)].iter().enumerate(){
        for code in 0..3usize.pow(7){
            let mut unit=digits(code,7,b"*?.");
            for (j,c) in unit.iter_mut().enumerate(){if *c==b'*'{*c=seed[j];}}
            for turn in 0..=1{
                let mut text=Vec::new();
                for i in 0..2{
                    if i>0{text.push(b'?');}
                    text.extend_from_slice(&unit);
                    if turn==1{text.push(b'?');text.extend_from_slice(word);}
                }
                print_count(&mut out,[5,text.len(),idx,code,turn],&text,word)?;
            }
        }
    }
    out.flush()
}

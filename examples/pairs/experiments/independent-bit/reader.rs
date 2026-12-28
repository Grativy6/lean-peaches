//! Work with actual physical positions for all four starts.
//! No promise about higher bits comes from the decimal parser.
use std::io::{self,Write};

fn parse_bits(word:&str)->[bool;139]{
    let mut out=[false;139];
    for d in word.bytes(){
        assert!(d.is_ascii_digit());
        let mut carry=d-b'0';
        for b in &mut out {
            let v=10*u8::from(*b)+carry;
            *b=v%2==1; carry=v/2;
        }
        assert_eq!(carry,0)
    }
    out
}
fn test<const N:usize>(bits:&[[bool;N]],labels:&[usize],plan:&[u8;N],t:usize,e:usize)->usize{
    for i in 0..bits.len(){ for j in i+1..bits.len(){
        if labels[i]==labels[j]{continue}
        let mut apart=0;
        let mut strict=false;
        for k in 0..N{
            if bits[i][k]!=bits[j][k]{
                if plan[k]==2 {strict=true;break}
                if plan[k]==1 {apart+=1}
            }
        }
        if !strict && apart<=2*t+e{return 100*i+j}
    }}
    0
}
fn main(){
    let mut w=io::BufWriter::new(io::stdout().lock());
    let bits:Vec<_>=include_str!("OtherFortyThree.terms").lines()
        .filter_map(|row|row.strip_prefix("asN ")).take(4).map(parse_bits).collect();
    assert_eq!(bits.len(),4);
    let donor:Vec<_>=(0..139).filter(|&i|bits[0][i]!=bits[1][i]).collect();
    assert_eq!(donor.len(),29);
    for used in 0..=1{
        for n in 0..=donor.len()-used{
            for middle in 0..3{for high in 0..3{
                let mut state=[0u8;139];
                if used==1 {state[donor[0]]=2}
                for j in used..used+n{state[donor[j]]=1}
                state[136]=middle;state[138]=high;
                for t in 0..=15{for e in 0..=2{
                    let result=test(&bits,&[1,0,0,1],&state,t,e);
                    writeln!(w,"2 {used} {n} {middle} {high} {t} {e} {result}").unwrap()
                }}
            }}
        }
    }
    let values=[5,7,9,11,13,15,17,19,23,90];
    let signals=values.map(|v|std::array::from_fn::<bool,7,_>(|j|v>>j&1==1));
    let limits=values.map(|n|match n{23=>3,90=>2,_=>n/2});
    for code in 0..2187{
        let mut x=code;
        let plan=std::array::from_fn::<u8,7,_>(|_|{let v=x%3;x/=3;v as u8});
        for row in 0..2{for t in 0..=2{for e in 0..=2{
            let f=if row==0{&limits}else{&values};
            let result=test(&signals,f,&plan,t,e);
            writeln!(w,"{row} {code} 0 0 0 {t} {e} {result}").unwrap()
        }}}
    }
}

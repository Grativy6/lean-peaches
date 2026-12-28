//! A client of the unmodified B02 library. All approvals are synthetic.
#![forbid(unsafe_code)]
use offer::{with_offer, join, Context, Issuer, compare, Finding::*};
use std::io::{self,BufRead};
use std::num::NonZeroUsize;
fn main(){
    for line in io::stdin().lock().lines(){
        let line=line.unwrap();
        let mut parts=line.split_ascii_whitespace();
        let age=parts.next().unwrap().parse().unwrap();
        let k=parts.next().unwrap().parse::<usize>().unwrap();
        let mut issuer=Issuer::new(NonZeroUsize::new(k).unwrap(),age);
        let mut sent=Vec::new();
        for item in parts{
            if let Ok(mark)=issuer.issue(item.parse().unwrap()){sent.push(mark)}
        }
        let cur=*sent.last().expect("at least one issue");
        // For this example a role projection and a completion export the same mark.
        let just_buyer=with_offer(cur, |s|s.buyer_yes().into_record());
        let complete=with_offer(cur, |s|join(s.buyer_yes(),s.seller_yes()).into_record());
        assert_eq!(just_buyer,complete);
        let mut comparisons=Vec::new();
        for (i,old) in sent.iter().enumerate(){
            let mut row=format!("{i}/{}-{}/",old.terms,old.slot);
            for mask in 0..8{
                let ctx=Context{same_stream_and_rule:mask&1!=0,delivery_within_bound:mask&2!=0,
                    intact_issuer_and_receipts:mask&4!=0};
                row.push(match compare(cur,*old,ctx){
                    SameIssuance=>'S',DifferentIssuance=>'D',Unresolved=>'?'
                })
            }
            comparisons.push(row);
        }
        println!("{}",comparisons.join(" "));
    }
}

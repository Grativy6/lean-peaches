use offer::{Mark, Context, Issuer, Refusal, compare, with_offer, join, Finding::*};
use std::num::NonZeroUsize;
use std::io::{self, BufRead};

fn controls() {
    let mut desk = Issuer::new(NonZeroUsize::new(2).unwrap(), 2);
    let original = desk.issue(17).unwrap();
    let accepted = with_offer(original, |x| join(x.buyer_yes(), x.seller_yes()).into_record());
    let one = with_offer(original, |x| x.buyer_yes().into_record());
    assert_eq!(accepted, one);
    assert_eq!(std::mem::size_of::<offer::Yes<offer::Buyer>>(),std::mem::size_of::<Mark>());
    let scope = Context { same_stream_and_rule: true, delivery_within_bound: true, intact_issuer_and_receipts:true };
    assert_eq!(compare(original,one,scope),SameIssuance);
    assert_eq!(compare(original,one,Context{ same_stream_and_rule:false, ..scope }),Unresolved);
    assert_eq!(compare(original,one,Context{ intact_issuer_and_receipts:false, ..scope }),Unresolved);
    let middle = desk.issue(42).unwrap();
    let returned = desk.issue(17).unwrap();
    assert_eq!([original.slot,middle.slot,returned.slot],[0,0,1]);
    assert_eq!(compare(returned,one,scope),DifferentIssuance);
    let mut full = Issuer::new(NonZeroUsize::new(2).unwrap(),2);
    full.issue(17).unwrap(); full.issue(17).unwrap();
    assert_eq!(full.issue(17),Err(Refusal::NeedAnotherSlot));
    assert_eq!(full.issue(17),Err(Refusal::NeedAnotherSlot));
    full.issue(42).unwrap();
    assert_eq!(full.issue(17).unwrap(), original);
    // Losing the live scope at a handoff changes the evidence available.
    let mut replaced = Issuer::new(NonZeroUsize::new(2).unwrap(), 2);
    let impostor = replaced.issue(17).unwrap();
    assert_eq!(impostor,one);
    assert_eq!(compare(impostor,one,Context{same_stream_and_rule:false,..scope}),Unresolved);
    // Deliberately false host assertion. The compact values alone cannot catch it.
    assert_eq!(compare(impostor,one,scope),SameIssuance);
    let mut late = Issuer::new(NonZeroUsize::new(2).unwrap(),1);
    let first=late.issue(17).unwrap();
    late.issue(17).unwrap();
    let third=late.issue(17).unwrap();
    assert_eq!(first,third);
    assert_eq!(compare(third,first,Context{delivery_within_bound:false,..scope}),Unresolved);
    assert_eq!(compare(third,first,scope),SameIssuance);
    let mut edge=Issuer::new(NonZeroUsize::new(usize::MAX).unwrap(),usize::MAX);
    assert_eq!(edge.issue(u32::MAX).unwrap().slot,0);
    eprintln!("PASS live join, one and two roles projected to the same mark, age, wrap, restart, and refusal without state change.");
    eprintln!("LIMIT false host assumptions can promote an old or foreign record to a match.");
}
fn main() {
    controls();
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();
        let mut parts=line.split_whitespace();
        let d:usize=parts.next().unwrap().parse().unwrap();
        let k:NonZeroUsize=parts.next().unwrap().parse().unwrap();
        let mut issuer=Issuer::new(k,d);
        let mut marks=Vec::new();
        for x in parts {
            match issuer.issue(x.parse().unwrap()) {
                Ok(t)=>marks.push(t.slot.to_string()),
                Err(Refusal::NeedAnotherSlot)=>{marks.push("X".into());break}
            }
        }
        println!("{}",marks.join(" "));
    }
}

#![forbid(unsafe_code)]
//! A quote's wording is not its issuance. Draft-only, no IO or credentials.
//! All receipts in this example come from a single honest issuer.
//! A term key is a caller-supplied exact identifier for equal terms.

use std::collections::{BTreeMap, VecDeque};
use std::marker::PhantomData;
use std::num::NonZeroUsize;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mark {
    pub terms: u32,
    pub slot: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Refusal {
    NeedAnotherSlot,
}

/// The last d terms and the next occurrence phase per term. Refusing an
/// issuance does not advance the window or mutate a counter.
pub struct Issuer {
    slots: NonZeroUsize,
    age: usize,
    recent: VecDeque<u32>,
    phase: BTreeMap<u32, usize>,
}

impl Issuer {
    pub fn new(slots: NonZeroUsize, max_age: usize) -> Self {
        Self { slots, age: max_age, recent: VecDeque::new(), phase: BTreeMap::new() }
    }

    pub fn issue(&mut self, terms: u32) -> Result<Mark, Refusal> {
        let k = self.slots.get();
        if self.recent.iter().filter(|x| **x == terms).count() >= k {
            return Err(Refusal::NeedAnotherSlot);
        }
        let curr = self.phase.entry(terms).or_insert(0);
        let answer = Mark { terms, slot: *curr };
        *curr = if *curr == k-1 { 0 } else { *curr+1 };
        if self.age != 0 {
            if self.recent.len() == self.age {
                self.recent.pop_front();
            }
            self.recent.push_back(terms);
        }
        Ok(answer)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Finding {
    SameIssuance,
    DifferentIssuance,
    Unresolved,
}

/// Inputs here are host assumptions, never authorizations. The transport
/// must supply stream, term-equality policy, age and intact-issuer evidence
/// independently. There is no way to read them out of two identical marks.
#[derive(Clone, Copy)]
pub struct Context {
    pub same_stream_and_rule: bool,
    pub delivery_within_bound: bool,
    pub intact_issuer_and_receipts: bool,
}

pub fn compare(current: Mark, earlier: Mark, context: Context) -> Finding {
    if !(context.same_stream_and_rule && context.delivery_within_bound
         && context.intact_issuer_and_receipts) {
        return Finding::Unresolved;
    }
    if current == earlier { Finding::SameIssuance } else { Finding::DifferentIssuance }
}

// A local Rusty PEACHES experiment. Lifetimes attach the decision to a
// single invocation. They do not get serialized.
type Brand<'id> = PhantomData<fn(&'id ()) -> &'id ()>;
pub struct Session<'id>(Mark, Brand<'id>);
pub struct Buyer;
pub struct Seller;
pub struct Yes<'id, Role>(Mark, Brand<'id>, PhantomData<Role>);
pub struct Together<'id>(Mark, Brand<'id>);

pub fn with_offer<R>(current: Mark, work: impl for<'id> FnOnce(Session<'id>) -> R) -> R {
    work(Session(current, PhantomData))
}

impl<'id> Session<'id> {
    pub fn buyer_yes(&self) -> Yes<'id, Buyer> { Yes(self.0, PhantomData, PhantomData) }
    pub fn seller_yes(&self) -> Yes<'id, Seller> { Yes(self.0, PhantomData, PhantomData) }
}

impl<'id, Role> Yes<'id, Role> {
    pub fn into_record(self) -> Mark { self.0 }
}

/// Both approvals are consumed and the two roles must come from this scope.
/// The host supplies who is allowed to produce each input.
pub fn join<'id>(buyer: Yes<'id, Buyer>, _seller: Yes<'id, Seller>) -> Together<'id> {
    Together(buyer.0, PhantomData)
}

impl Together<'_> {
    pub fn into_record(self) -> Mark { self.0 }
}

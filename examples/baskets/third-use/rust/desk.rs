#![forbid(unsafe_code)]
//! Two-use desk. A state is changed only by accepted issuances.
//! The split-write control builds snapshots deliberately, without disk I/O.

use std::io::{self,BufRead};

const TERMS: u32 = 17;
const MAX: u32 = 129_140_163; // 3^17
const LEGACY_MASK: u32 = (1<<TERMS)-1;

#[derive(Debug,Clone,Copy,PartialEq,Eq)]
enum Reply { First, Second, Refuse }

#[derive(Debug,Clone,Copy,PartialEq,Eq)]
struct Packed(u32);
impl Packed {
    fn from(x:u32)->Option<Self>{(x<MAX).then_some(Self(x))}
    fn issue(&mut self,i:u32)->Reply{
        assert!(i<TERMS);
        let place=3u32.pow(i);
        match (self.0/place)%3 {
            0=>{self.0+=place; Reply::First}
            1=>{self.0+=place; Reply::Second}
            _=>Reply::Refuse
        }
    }
    fn counts(self)->[u32;17] {
        std::array::from_fn(|i| self.0/3u32.pow(i as u32)%3)
    }
}

#[derive(Debug,Clone,Copy,PartialEq,Eq)]
struct Extension { original:u32, spent:u32 }
impl Extension {
    fn read(original:u32,spent:u32)->Option<Self>{
        ((original|spent)<=LEGACY_MASK && (original&spent)==0).then_some(Self{original,spent})
    }
    fn issue(&mut self,i:u32)->Reply{
        assert!(i<TERMS);
        let mask=1<<i;
        if self.spent&mask!=0 {return Reply::Refuse}
        let old=self.original;
        self.original ^= mask;
        if old&mask==0 {Reply::First}
        else {self.spent |= mask; Reply::Second}
    }
    fn counts(self)->[u32;17] {
        std::array::from_fn(|i| ((self.original>>i)&1)+2*((self.spent>>i)&1))
    }
}

fn controls() {
    assert_eq!(3u32.pow(TERMS),MAX);
    assert!(Packed::from(MAX).is_none() && Packed::from(MAX-1).is_some());
    assert!(Extension::read(1<<17,0).is_none());
    assert!(Extension::read(1,1).is_none());
    let mut all=Packed::from(0).unwrap();
    let mut split=Extension::read(0,0).unwrap();
    for i in 0..TERMS {
        assert_eq!(all.issue(i),Reply::First);
        assert_eq!(split.issue(i),Reply::First);
        let old=split;
        assert_eq!(all.issue(i),Reply::Second);
        assert_eq!(split.issue(i),Reply::Second);
        // A simulated snapshot between the two distinct field writes.
        let mut wrong=Extension::read(split.original,old.spent).expect("looks valid");
        assert_eq!(wrong.counts()[i as usize],0);
        assert_eq!(wrong.issue(i),Reply::First);
        assert!(Extension::read(old.original,split.spent).is_none());
        let before=(all,split);
        assert_eq!(all.issue(i),Reply::Refuse);
        assert_eq!(split.issue(i),Reply::Refuse);
        assert_eq!((all,split),before);
    }
    assert_eq!(split.original,0);
    assert_eq!(split.spent,LEGACY_MASK);
    assert_eq!(all.0,MAX-1);
    eprintln!("PASS 17 keys, last state {}, 17 correct refusals with no change",all.0);
    eprintln!("CONTROL original-first intermediate looked unused on all 17. Spent-first intermediate rejected on all 17.");
    eprintln!("Native Rust sample sizes: packed {} bytes, separate fields {} bytes. Logical prices: 27 and 34 bits.",
              std::mem::size_of::<Packed>(),std::mem::size_of::<Extension>());
}

fn main(){
    controls();
    for line in io::stdin().lock().lines(){
        let mut a=Packed::from(0).unwrap();
        let mut b=Extension::read(0,0).unwrap();
        let mut result=String::new();
        for id in line.unwrap().split_whitespace(){
            let i=id.parse::<u32>().unwrap();
            let before=(a,b);
            let r=a.issue(i);
            assert_eq!(r,b.issue(i));
            assert_eq!(a.counts(),b.counts());
            if r==Reply::Refuse {assert_eq!((a,b),before)}
            result.push(match r {Reply::First=>'0',Reply::Second=>'1',Reply::Refuse=>'X'});
        }
        println!("{} {} {} {}",result,a.0,b.original,b.spent);
    }
}

//! Generate from eight mandatory complementary cells, then try fixed depth caps.
//! Each bit in a u64 is a point in row-major order, index 8*a+b.
#![forbid(unsafe_code)]
use std::collections::BTreeSet;

#[derive(Clone,Copy,PartialEq,Eq,PartialOrd,Ord)]
struct Tile(u8,u8);
impl Tile {
    fn mask(self)->u64{
        let mut t=0u64;
        for a in 0..8 {
            if self.0&(1<<a)!=0 {t|=(self.1 as u64)<<(8*a);}
        }
        t
    }
    fn full()->Self{Tile(255,255)}
    fn project(s:u64)->Self{
        let mut t=Tile(0,0);
        for i in 0..64{ if s&(1<<i)!=0{t.0|=1<<(i/8);t.1|=1<<(i%8)} }
        t
    }
}

fn visit(pivot:usize,remaining:u64,options:&[Vec<Tile>],used:&mut Vec<Tile>,out:&mut BTreeSet<Vec<Tile>>){
    if pivot==8{
        // Eight mandatory tiles use >=24 of 27 cells. Any ninth tile is the entire remainder.
        assert!(remaining.count_ones()<=3);
        let mut parts=used.clone();
        if remaining!=0{
            let t=Tile::project(remaining);
            if remaining.count_ones()!=3 || t.mask()!=remaining{return}
            parts.push(t);
        }
        parts.sort_unstable();
        assert!(out.insert(parts));
        return;
    }
    for &t in &options[pivot]{
        let cells=t.mask();
        if cells&remaining!=cells{continue}
        used.push(t);visit(pivot+1,remaining^cells,options,used,out);used.pop();
    }
}
fn partitions()->(u64,BTreeSet<Vec<Tile>>){
    let mut board=0;
    for i in 0..64{if (i/8)&(i%8)==0{board|=1u64<<i}}
    assert_eq!(board.count_ones(),27);
    let mut candidates=Vec::new();
    for a in [1usize,3,2,5,4,6,7,0]{
        let b=7-a;
        let mut allowed=Vec::new();
        for x in 1u8..=255{
            if x&(1<<a)==0{continue}
            for y in 1u8..=255{
                if y&(1<<b)==0{continue}
                let m=Tile(x,y).mask();
                if m&!board==0 && m.count_ones()>=3{allowed.push(Tile(x,y))}
            }
        }
        assert_eq!(allowed.len(),if a==0||a==7{120}else{11});
        candidates.push(allowed)
    }
    let mut out=BTreeSet::new();
    visit(0,board,&candidates,&mut Vec::new(),&mut out);
    (board,out)
}
struct Case<'a>{tiles:&'a [Tile],clear:u64}
impl Case<'_>{
    fn cuts(&self,state:Tile)->Vec<(String,Tile,Tile)>{
        let mut result=Vec::new();
        for side in [true,false]{
            let all=if side{state.0}else{state.1};
            let mut free=all;
            let mut unions=vec![0u8];
            // Endpoints that meet one surviving block cannot be separated by this speaker.
            while free!=0{
                let mut part=1<<free.trailing_zeros();
                loop{
                    let old=part;
                    for &Tile(a,b) in self.tiles{
                        if a&state.0==0 || b&state.1==0{continue}
                        let axis=if side{a}else{b};
                        if axis&part!=0{part|=axis;}
                    }
                    if part==old{break}
                }
                assert_eq!(part&free,part);
                free^=part;
                for j in 0..unions.len(){unions.push(unions[j]|part);}
            }
            for s in unions{
                let other=all^s;
                if s==0 || s>=other{continue}
                if side{
                    result.push((format!("A{s:02x}"),Tile(s,state.1),Tile(other,state.1)));
                } else {
                    result.push((format!("B{s:02x}"),Tile(state.0,s),Tile(state.0,other)));
                }
            }
        }
        result
    }
    fn fits(&self,state:Tile,fuel:u8,cap:Option<u32>)->bool{
        if let Some(limit)=cap{
            let diagonal=(state.0&state.1.reverse_bits()).count_ones();
            if diagonal<=limit{return true}
        }else if state.mask()&self.clear==0 || self.tiles.contains(&state){return true}
        if fuel==0{return false}
        self.cuts(state).into_iter().any(|(_,x,y)|
            self.fits(x,fuel-1,cap) && self.fits(y,fuel-1,cap))
    }
}
// Generate the relabeling orbit by a rotation, a transposition and exchanging roles.
fn relabel(s:u8,mode:usize)->u8{
    let mut result=0;
    for v in 0..8{
        let w=match mode{
            0=>((v<<1)&7)|(v>>2),
            1=>(v&4)|((v&1)<<1)|((v&2)>>1),
            _=>v
        };
        if s&(1<<v)!=0{result|=1<<w}
    }
    result
}
fn family(tiles:&[Tile],cases:&[Vec<Tile>])->usize{
    let mut queue=vec![tiles.to_vec()];
    let mut orbit=BTreeSet::new();
    while let Some(row)=queue.pop(){
        if !orbit.insert(row.clone()){continue}
        for k in 0..3{
            let mut image:Vec<_>=row.iter().map(|t| if k==2{Tile(t.1,t.0)}else{Tile(relabel(t.0,k),relabel(t.1,k))}).collect();
            image.sort_unstable();queue.push(image);
        }
    }
    orbit.iter().map(|x|cases.binary_search(x).unwrap()+1).min().unwrap()
}
fn main(){
    let (clear,cases)=partitions();
    let ordered:Vec<_>=cases.into_iter().collect();
    for tiles in &ordered{
        let c=Case{tiles,clear};
        let top=Tile::full();
        let m=(0..=14).find(|&d|c.fits(top,d,None)).unwrap_or(99);
        let d=(0..=8).find(|&n|c.fits(top,2,Some(n))).unwrap();
        let mut labels:Vec<_>=c.cuts(top).into_iter().map(|(q,_,_)|q).collect();
        labels.sort();
        let head=if labels.is_empty(){"-".to_owned()}else{labels.join(",")};
        for t in tiles{print!("{:02x}{:02x} ",t.0,t.1)}
        println!("{m} {d} {} {head}",family(tiles,&ordered));
    }
}

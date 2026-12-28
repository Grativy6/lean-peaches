// Test an explicit reading policy. The other reader searches for an optimum.
#[derive(Clone)]
struct Row { bits: Vec<i32>, answer: usize }
fn small(n: usize, answer:usize)->Row {
    Row { bits:(0..7).map(|d|if (n>>d)&1==1 {1} else {-1}).collect(), answer }
}
fn big(s:&str, yes:bool)->Row {
    // Long division, taking the low bit after each pass.
    let mut digits:Vec<_>=s.bytes().map(|b|b-b'0').collect();
    let bits=(0..139).map(|_|{
        let mut carry=0;
        for d in &mut digits {let a=*d+10*carry;*d=a/2;carry=a%2}
        if carry==1 {1}else{-1}
    }).collect();
    assert!(digits.iter().all(|x|*x==0));
    Row {bits,answer:yes as usize}
}
fn panel(g:usize)->Vec<Row>{
    if g==2 {
        return vec![big("862346668373792835760175",true),
          big("9985152333594297462852007050927693361199",false),
          big("97097438265354544109475906553460355493935",false),
          big("445546581992395530695971504563591004024879",true)]
    }
    let mut list=Vec::new();
    for k in 2..=9{
        for n in [2*k+1,match k{2=>90,3=>23,_=>0}]{
            if n!=0{list.push(small(n,if g==0{k}else{n}))}
        }
    }
    list
}
fn diff(p:&[Row],a:usize,b:usize)->Vec<usize>{
    assert_ne!(p[a].answer,p[b].answer);
    (0..p[a].bits.len()).filter(|&i|p[a].bits[i]!=p[b].bits[i]).collect()
}
fn groups(g:usize,p:&[Row])->Vec<Vec<usize>> {
    // Fixed prices. Each witness pair forces its own disjoint group.
    let ids=match g{0=>vec![(0,2),(4,6),(0,6),(1,5)],
                    1=>vec![(0,2),(4,6),(0,6),(2,3)],_=>vec![(0,1),(2,3)]};
    let groups:Vec<_>=ids.into_iter().map(|(a,b)|diff(p,a,b)).collect();
    for d in 0..p[0].bits.len(){assert!(groups.iter().filter(|s|s.contains(&d)).count()<=1)}
    for i in 0..p.len(){
        for j in i+1..p.len(){
            if p[i].answer==p[j].answer{continue}
            let s=diff(p,i,j);
            assert!(groups.iter().any(|u|u.iter().all(|b|s.contains(b))));
            if s.len()==1{println!("{g} 2 {i} {j} {} 0 0",s[0])}
        }
    }
    groups
}
fn plans(n:usize,r:usize)->usize{
    // Distribute r indistinguishable queries among n interchangeable positions.
    let mut count=vec![0; r+1];count[0]=1;
    for _ in 0..n{for j in 1..=r {count[j]+=count[j-1]}}
    count[r]
}
fn bound(g:usize,p:&[Row],t:i32)->i32{
    // A truthful prefix has to distinguish each differently labelled rival t+1 times
    // if only t questions remain. See ARGUMENT.md for the suffix adversary.
    if g==2{
        let first=diff(p,2,0);
        let last=diff(p,2,3);
        assert!(last.iter().all(|d| !first.contains(d)));
        return 2*(t+1)+t
    }
    let costs=|c,others:[usize;3],d|others.iter().filter(|&&j|diff(p,c,j).contains(&d)).count();
    let separate=diff(p,5,9); // 11 versus 19
    for d in 0..p[0].bits.len(){
        let a=costs(5,[4,7,1],d);
        let b=costs(9,[8,3,1],d);
        assert!(a<=1&&b<=1);
        if separate.contains(&d){assert!(a==0||b==0)}
    }
    3*(t+1)+1+t
}

#[derive(Clone,Copy)]
struct State { head:i32, yes:i32, no:i32, r:i32, votes:[i32;3] }
enum Next { Read(usize), Answer(usize) }
impl State{
 fn next(self,g:usize)->Next{
    if self.head==0{return Next::Read(if g==2{138}else{1})}
    if g==2{
        let v=self.votes[0];
        return if v.abs()>self.r{Next::Answer((v.signum()==self.head)as usize)}
          else{Next::Read(85)}
    }
    for s in [-1,1]{
        let w=self.votes.map(|x| x*s>self.r);
        if w.into_iter().filter(|x|*x).count()>=2{
            let mut key=(self.head>0)as usize;
            for (j,x) in w.iter().enumerate(){if *x==(s==1){key+=2<<j}}
            let row=if key==13{90}else{key*2+1};
            let limit=match key{11=>3,13=>2,_=>key};
            return Next::Answer(if g==0{limit}else{row})
        }
    }
    if let Some(i)=self.votes.iter().position(|x|*x==0){return Next::Read(2+i)}
    let mut order=[0,1,2];order.sort_unstable_by_key(|&i|self.votes[i]);
    Next::Read(2+order[1])
 }
 fn hear(mut self,g:usize,d:usize,b:i32)->State{
    if self.head==0{
        if b==1{self.yes+=1}else{self.no+=1}
        if self.yes.max(self.no)>self.r{
            self.head=b;
            self.r-=self.yes.min(self.no);
        }
    }else{
        let i=if g==2{0}else{d-2};
        if self.votes[i]*b<0{self.r-=1}
        self.votes[i]+=b;
        if g!=2&&self.votes.iter().all(|v|*v*b>0){
            for v in &mut self.votes{*v-=b}
            self.r-=1;
        }
    }
    assert!(self.r>=0);
    self
 }
}
fn worst(g:usize,p:&Row,s:State,t:i32,e:i32)->i32{
    match s.next(g){
        Next::Answer(a)=>{assert_eq!(a,p.answer);0}
        Next::Read(i)=>{
            let b=p.bits[i];
            let mut cost=worst(g,p,s.hear(g,i,b),t,e);
            if t>0 {cost=cost.max(worst(g,p,s.hear(g,i,-b),t-1,e))}
            if e>0 {cost=cost.max(worst(g,p,s,t,e-1))}
            cost+1
        }
    }
}
fn main(){
    for g in 0..3{
        let p=panel(g);
        for (i,r) in p.iter().enumerate(){
            for (d,&v) in r.bits.iter().enumerate(){
                println!("{g} 0 {i} {d} {} {} 0",(v>0)as usize,r.answer);
            }
        }
        let groups=groups(g,&p);
        for t in 0..=3{for e in 0..=1{
            let m=(2*t+e+1)as usize;
            let total:usize=groups.iter().map(|s|plans(s.len(),m)).product();
            let start=State{head:0,yes:0,no:0,r:t,votes:[0;3]};
            let cost=p.iter().map(|row|worst(g,row,start,t,e)).max().unwrap();
            assert_eq!(cost,bound(g,&p,t)+e);
            println!("{g} 1 {t} {e} {} {total} {cost}",groups.len()*m);
        }}
    }
}

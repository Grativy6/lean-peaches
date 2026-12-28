From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence.
Import ListNotations.
Open Scope Z_scope.

Definition Pt:=(Z*Z)%type.
Definition norm(a b:Z):=a*a+a*b+b*b.
Definition atNorm(n:Z)(p:Pt):=norm(fst p)(snd p)=n.
Definition first(p:Pt):=0<fst p /\ 0<=snd p.
Definition turn(p:Pt):Pt:=(-snd p,fst p+snd p).
Definition ring6(p:Pt):=
 let x:=fst p in let y:=snd p in
 [p;(-y,x+y);(-x-y,x);(-x,-y);(y,-x-y);(x+y,-x)].
Definition live(n:Z):=exists a b,norm a b=n.
Definition Rep(n a b:Z):=0<a /\ 0<=b /\ norm a b=n.
Definition covers(i j:Z):=forall a b,Rep i a b->exists c d,Rep j c d /\ a*d=b*c.
Definition profile(i j:Z):=live i /\ covers i j /\ covers j i.
Theorem identity (a b:Z):4*norm a b=3*a*a+(a+2*b)*(a+2*b).
Proof. unfold norm;ring. Qed.
Theorem rotation (v:Pt):norm(fst(turn v))(snd(turn v))=norm(fst v)(snd v).
Proof. unfold turn;cbn[fst snd];unfold norm;ring. Qed.
Theorem back (p:Pt):turn(turn(turn(turn(turn(turn p)))))=p.
Proof. destruct p;unfold turn;cbn[fst snd];f_equal;ring. Qed.
Theorem sixth (p:Pt):length(ring6 p)=6%nat.
Proof. reflexivity. Qed.
Theorem stays {p q:Pt}{n:Z}(h:atNorm n p)(v:In q(ring6 p)):atNorm n q.
Proof.
 destruct p as[x y];cbn[ring6 In fst snd]in v.
 destruct v as[<-|[<-|[<-|[<-|[<-|[<-|t]]]]]];try contradiction;
 unfold atNorm,norm in *;cbn[fst snd]in *;rewrite <-h;ring.
Qed.
Theorem distinct {p:Pt}{n:Z}(u:0<n)(h:atNorm n p):NoDup(ring6 p).
Proof.
 destruct p as[x y]. unfold atNorm,norm in h;cbn[fst snd]in h.
 assert(a:x<>0 \/ y<>0)by nia.
 cbn[ring6 fst snd]. repeat constructor;cbn[In];intuition (try contradiction;try match goal with H:(_, _)=(_,_)|-_=>injection H;lia end).
Qed.
Theorem wedge {n:Z}(u:0<n)(h:live n):exists a b,Rep n a b.
Proof.
 destruct h as[x[y e]]. assert(a:x<>0 \/ y<>0)by(unfold norm in e;nia).
 assert(q:exists t,In t(ring6(x,y)) /\ first t).
 { cbn[ring6 fst snd In].
   assert(w:(0<x /\ 0<=y) \/ (0< -y /\ 0<=x+y) \/ (0< -x-y /\ 0<=x) \/ (0< -x /\ 0<= -y) \/ (0<y /\ 0<= -x-y) \/ (0<x+y /\ 0<= -x))by lia.
   destruct w as[w|[w|[w|[w|[w|w]]]]];
   first[solve[exists(x,y);unfold first;cbn[fst snd];intuition lia]|
    solve[exists(-y,x+y);unfold first;cbn[fst snd];intuition lia]|
    solve[exists(-x-y,x);unfold first;cbn[fst snd];intuition lia]|
    solve[exists(-x,-y);unfold first;cbn[fst snd];intuition lia]|
    solve[exists(y,-x-y);unfold first;cbn[fst snd];intuition lia]|
    solve[exists(x+y,-x);unfold first;cbn[fst snd];intuition lia]]. }
 destruct q as[[i j][r[s t]]];exists i,j;exact(conj s(conj t(stays(p:=(x,y))(n:=n)e r))).
Qed.
Theorem axis_only {p q:Pt}(a:first p)(b:first q)(v:In q(ring6 p)):p=q.
Proof.
 destruct p as[x y],q as[z w];unfold first in *;cbn[ring6 In fst snd]in *.
 destruct v as[e|[e|[e|[e|[e|[e|t]]]]]];[assumption| | | | | |contradiction];injection e;lia.
Qed.

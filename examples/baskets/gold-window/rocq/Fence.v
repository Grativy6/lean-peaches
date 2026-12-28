From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial.
Import ListNotations.
Open Scope Z_scope.

Definition delta(h z:Z):=2291796067500*h-6000000000000*z.
Definition band1000(h:Z):=exists z,-1000020736<delta h z /\ delta h z<1000020736.
Definition six(h:Z):=h=4181 \/ h=6765 \/ h=10946 \/ h=13530 \/ h=15127 \/ h=17711.
Theorem projection {i j m:Z}(r:Twins m i j):
 exists z,near(m*j)-near(m*i)=m*(9*(j-i)-6*z).
Proof.
 destruct r as[e w];unfold spoke,axis in e;unfold gap in w.
 exists((9*j-near j)/6-(9*i-near i)/6).
 pose proof(Z.div_mod(9*j-near j)6(ltac:(lia))).
 pose proof(Z.div_mod(9*i-near i)6(ltac:(lia))).
 replace(9*(j-i)-6*((9*j-near j)/6-(9*i-near i)/6))with(near j-near i)by lia;nia.
Qed.
Theorem strip {i j m:Z}(p:0<i)(v:i<j)(t:0<m)(r:Twins m i j):
 exists z,-1000000000000-m*j<m*delta(j-i)z /\ m*delta(j-i)z<1000000000000+m*j.
Proof.
 destruct(projection r)as[z d]. pose proof(bounded(n:=m*i)(ltac:(nia)))as a.
 pose proof(bounded(n:=m*j)(ltac:(nia)))as b. unfold band in a,b.
 exists z. assert(f:m*delta(j-i)z=1000000000000*(near(m*j)-near(m*i))-
      6708203932500*(m*j-m*i))by(rewrite d;unfold delta;ring).
 assert(m*i<m*j)by nia;lia.
Qed.
Theorem possible {i j:Z}(p:0<i)(v:i<j)(t:j<=20736)(r:Twins 1000 i j):
 band1000(j-i).
Proof. destruct(strip(m:=1000)p v(ltac:(lia))r)as[z[a b]]. exists z;lia. Qed.
Theorem narrow {h:Z}(d:0<h)(e:h<20736)(r:band1000 h):six h.
Proof.
 destruct r as[z[a b]].
 set(x:=4181*h-10946*z). set(y:=6765*z-2584*h).
 assert(t:h=6765*x+10946*y)by(unfold x,y;ring).
 assert(f:6000000000000*x=10946*delta h z+245145000*h)by(unfold delta,x;ring).
 assert(g:6000000000000*y=396637500*h-6765*delta h z)by(unfold delta,y;ring).
 assert(s:delta h z=396637500*x-245145000*y)by(unfold delta,x,y;ring).
 assert(u:x= -1 \/ x=0 \/ x=1 \/ x=2)by lia.
 assert(l:y= -1 \/ y=0 \/ y=1 \/ y=2)by lia.
 unfold six. destruct u as[u|[u|[u|u]]],l as[l|[l|[l|l]]];lia.
Qed.
Theorem gaps {i j:Z}(p:0<i)(v:i<j)(t:j<=20736)(r:Twins 1000 i j):six(j-i).
Proof. apply narrow;[lia|lia|exact(possible p v t r)]. Qed.

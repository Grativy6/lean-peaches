From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector Direction Sieve Race Horizon.
Import ListNotations.
Open Scope Z_scope.

Definition floor(x:Z):=root(180*x*x).
Definition Block(n m:Z):=forall i j,0<=i->i<j->j-i<n->~Twins m i j.
Theorem low {n:Z}(e:0<=n):0<=floor n /\ floor n*floor n<=180*n*n /\
    180*n*n<(floor n+1)*(floor n+1).
Proof. apply basic;nia. Qed.
Theorem cross {x y k:Z}(_u:0<=x)(_v:0<=y)(a:0<=k)(q:x*x*y*y<=k*k):x*y<=k.
Proof. nia. Qed.
Theorem subadd {x y:Z}(a:0<=x)(b:0<=y):
 floor x+floor y<=floor(x+y) /\ floor(x+y)<=floor x+floor y+1.
Proof.
 destruct(low a)as[r[u w]],(low b)as[s[v z]],(low(n:=x+y)(ltac:(lia)))as[m[p q]].
 assert(k:0<=180*x*y)by nia.
 assert(f:floor x*floor y<=180*x*y).
 { apply(cross r s k).
   pose proof(Z.mul_le_mono_nonneg_r _ _ (floor y*floor y)(ltac:(nia))u).
   pose proof(Z.mul_le_mono_nonneg_l _ _ (180*x*x)(ltac:(nia))v). nia. }
 assert(g:180*x*y<(floor x+1)*(floor y+1)).
 { apply ordered;[nia|].
   pose proof(proj1(Z.mul_lt_mono_pos_r ((floor y+1)*(floor y+1))_ _(ltac:(nia)))w).
   pose proof(Z.mul_le_mono_nonneg_l _ _ (180*x*x)(ltac:(nia))(Z.lt_le_incl _ _ z)). nia. }
 nia.
Qed.
Theorem strip_root {n:Z}(d:0<n):
 2*6708203932499*n<1000000000000*(floor n+1) /\
 1000000000000*floor n<2*6708203932500*n.
Proof.
 pose proof(low(n:=n)(ltac:(lia)))as g.
 split;apply ordered;nia.
Qed.
Theorem relative {i j m:Z}(a:0<=i)(v:i<j)(t:0<m)(e:Twins m i j):
 exists z,-1000000000000-m*(j-i)<m*delta(j-i)z /\
  m*delta(j-i)z<1000000000000+m*(j-i).
Proof.
 destruct(projection e)as[z d]. assert(p:0<m*(j-i))by nia.
 pose proof(subadd(x:=m*i)(y:=m*(j-i))(ltac:(nia))(ltac:(nia)))as f.
 replace(m*i+m*(j-i))with(m*j)in f by ring.
 pose proof(strip_root p)as r.
 assert(u:2*(near(m*j)-near(m*i))-2<=floor(m*(j-i)) /\
    floor(m*(j-i))<=2*(near(m*j)-near(m*i))+1).
 { unfold near;fold(floor(m*j));fold(floor(m*i)).
   pose proof(Z.div_mod(floor(m*i)+1)2(ltac:(lia)));pose proof(Z.mod_pos_bound(floor(m*i)+1)2(ltac:(lia))).
   pose proof(Z.div_mod(floor(m*j)+1)2(ltac:(lia)));pose proof(Z.mod_pos_bound(floor(m*j)+1)2(ltac:(lia)));lia. }
 assert(w:m*delta(j-i)z=1000000000000*(near(m*j)-near(m*i))-6708203932500*(m*(j-i)))
  by(rewrite d;unfold delta;ring).
 exists z;lia.
Qed.
Theorem uniform {b m n k:Z}(s:check n b=true)(v:0<k)(a:1000000000000<=k*(b-n))
 (d:n<=b)(t:k<=m):Block n m.
Proof.
 intros i j h p o r.
 destruct(relative(m:=m)h p(ltac:(lia))r)as[z[u w]].
 assert(1000000000000<=m*(b-n))by nia.
 destruct(separates(h:=j-i)s(ltac:(lia))o z);nia.
Qed.
Theorem all377 {m:Z}(a:0<m):Block 377 m<->87<=m.
Proof.
 split.
 - intro g;apply(full_disk a);intros i j x y z;apply g;lia.
 - intro t;apply(uniform(k:=87)far377);lia.
Qed.
Theorem all17 {m:Z}(a:0<m):Block 17 m<->5<=m.
Proof.
 split.
 - intro g. assert(c:3<=m).
   { apply(tiny a);intros i j x y z;apply g;lia. }
   destruct(Z_le_gt_dec 5 m);[lia|]. exfalso.
   assert(w:m=3 \/ m=4)by lia;destruct w as[->| ->];
    [apply(g 5 18)|apply(g 8 21)];try lia;apply agree;vm_compute;reflexivity.
 - intro t;apply(uniform(k:=5)far17);lia.
Qed.

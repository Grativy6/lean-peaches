From Stdlib Require Import List ZArith Ring Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Definition root(i:Z):=Z.sqrt i.
Definition near(n:Z):=(root(180*n*n)+1)/2.
Definition axis(n:Z):=9*n-near n.
Definition gap(m n:Z):=m*near n-near(m*n).
Definition spoke(n:Z):=axis n mod 6.
Definition Twins(m i j:Z):=spoke i=spoke j /\ gap m i=gap m j.
Definition display(m i:Z):=(spoke i,gap m i).
Definition band(n z:Z):=
 2*6708203932499*n < (2*z+1)*1000000000000 /\
 (2*z-1)*1000000000000 < 2*6708203932500*n.
Theorem basic {i:Z}(t:0<=i):
 0<=root i /\ root i*root i<=i /\ i<(root i+1)*(root i+1).
Proof.
 unfold root;pose proof(Z.sqrt_spec i t);pose proof(Z.sqrt_nonneg i);unfold Z.succ in *;lia.
Qed.
Theorem ordered {x y:Z}(a:0<=y)(b:x*x<y*y):x<y.
Proof. nia. Qed.
Theorem square {x:Z}(a:0<=x):root(x*x)=x.
Proof. unfold root;apply Z.sqrt_square;assumption. Qed.
Theorem bounded {n:Z}(d:0<n):band n(near n).
Proof.
 pose proof(basic(i:=180*n*n)(ltac:(nia)))as g.
 set(r:=root(180*n*n))in *.
 assert(u:2*6708203932499*n<1000000000000*(r+1))by(apply ordered;nia).
 assert(w:1000000000000*r<2*6708203932500*n)by(apply ordered;nia).
 unfold band,near;fold r;pose proof(Z.div_mod (r+1) 2(ltac:(lia)));pose proof(Z.mod_pos_bound(r+1)2(ltac:(lia)));lia.
Qed.
Theorem agree {m i j:Z}:Twins m i j<->display m i=display m j.
Proof. unfold Twins,display;split;[intros[a b];now rewrite a,b|intro f;injection f;tauto]. Qed.

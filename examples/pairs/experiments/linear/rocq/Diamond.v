From Stdlib Require Import Arith List Lia.
Require LastCrate.
Definition gap x y:=(x-y)+(y-x).
Definition marks L h:=h*L-h*h/2.
Definition height d n:=Nat.min n (S d).
Definition price d n:=marks (S d) (height d n).
Definition width L c j:=L-2*gap j c.
Fixpoint waste c n:=match n with
 |0=>0 |S j=>waste c j+2*gap j c end.
Fixpoint cells L c n:=match n with
 |0=>0 |S j=>cells L c j+width L c j end.

Lemma leftSum i c (le:i<=c):waste c i+i*i=i*(2*c+1).
Proof.
 induction i as[|i ih];[reflexivity|]. specialize(ih ltac:(lia)).
 cbn[waste];unfold gap;nia.
Qed.
Lemma rightSum c j:waste c(c+j)+j=c*c+c+j*j.
Proof.
 induction j as[|j ih].
 - rewrite !Nat.add_0_r. pose proof(leftSum _ _ (Nat.le_refl c));nia.
 - rewrite (Nat.add_succ_r c j). cbn[waste]. unfold gap;nia.
Qed.

Theorem clipped h:waste(h/2)h=h*h/2.
Proof.
 pose proof(Nat.div_mod h 2 ltac:(lia)). pose proof(Nat.mod_upper_bound h 2 ltac:(lia)).
 pose proof(Nat.div_mod (h*h)2 ltac:(lia)).
 pose proof(Nat.mod_upper_bound (h*h)2 ltac:(lia)).
 set(t:=h/2) in *.
 destruct(Nat.eq_dec h(t+t))as[e|ne].
 - pose proof(rightSum t t). rewrite e in *. nia.
 - assert(e:h=t+(t+1))by lia. pose proof(rightSum t(t+1)). rewrite e in *. nia.
Qed.

Lemma countRows L h j(cap:h<=L)(le:j<=h):cells L(h/2)j+waste(h/2)j=j*L.
Proof.
 induction j as[|j ih];[reflexivity|]. specialize(ih ltac:(lia)).
 pose proof(Nat.div_mod h 2 ltac:(lia)). pose proof(Nat.mod_upper_bound h 2 ltac:(lia)).
 cbn[cells waste]. unfold width,gap;nia.
Qed.
Theorem area L h(cap:h<=L):cells L(h/2)h=marks L h.
Proof.
 pose proof(countRows _ _ _ cap(Nat.le_refl h))as a.
 rewrite clipped in a. unfold marks;lia.
Qed.

Definition inside L c x y:=gap y c<=x /\ x+gap y c<L.
Fixpoint locate L c k n:nat*nat:=match n with
 |0=>(0,0)
 |S j=>if k<?cells L c j then locate L c k j else(gap j c+(k-cells L c j),j)
 end.
Lemma found L c k j (h:k<cells L c j):
 let u:=locate L c k j in
 snd u<j /\ inside L c(fst u)(snd u) /\ k+gap(snd u)c=cells L c(snd u)+fst u.
Proof.
 induction j as[|j ih];[cbn in h;lia|]. cbn[locate].
 destruct(Nat.ltb_spec k(cells L c j))as[lt|ge].
 - destruct(ih lt)as[a [b d]];split;[lia|auto].
 - cbn[cells]in h;unfold width in h. cbn[fst snd]. unfold inside;lia.
Qed.

Theorem near L c x y a b(left:inside L c x y)(right:inside L c a b):
 gap x a+gap y b<L.
Proof. unfold inside,gap in *;lia. Qed.

Definition point L h k:=locate L(h/2)k h.
Theorem counted L h k(cap:h<=L)(lt:k<marks L h):
 let u:=point L h k in
 snd u<h /\ inside L(h/2)(fst u)(snd u) /\
 k+gap(snd u)(h/2)=cells L(h/2)(snd u)+fst u.
Proof. rewrite <-(area _ _ cap)in lt;exact(found _ _ _ _ lt). Qed.

Theorem distinct L h i j(cap:h<=L)(li:i<marks L h)(lj:j<marks L h)
 (eq:point L h i=point L h j):i=j.
Proof.
 pose proof(proj2(proj2(counted _ _ _ cap li)))as a.
 pose proof(proj2(proj2(counted _ _ _ cap lj)))as b.
 rewrite eq in a;lia.
Qed.

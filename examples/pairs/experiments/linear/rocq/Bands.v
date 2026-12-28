From Stdlib Require Import Arith Lia.
Require Import Diamond.
Definition band L t x y:=
 (2*(L-t))*(y mod t)+(x+(L-t)*(y/t)) mod (2*(L-t)).

Theorem noWrap m x u(lt:x<u)(short:u<x+m):x mod m<>u mod m.
Proof.
 intro same. assert(pos:m<>0)by lia.
 pose proof(Nat.div_mod x m pos). pose proof(Nat.div_mod u m pos).
 destruct(Nat.le_gt_cases(u/m)(x/m));nia.
Qed.
Theorem closeMod m x u(close:gap x u<m)(same:x mod m=u mod m):x=u.
Proof.
 unfold gap in close. destruct(Nat.lt_trichotomy x u)as[lt|[eq|gt]];[|assumption|].
 - contradiction(noWrap m _ _ lt ltac:(lia) same).
 - contradiction(noWrap m _ _ gt ltac:(lia) (eq_sym same)).
Qed.
Lemma uniqueSlot m p q a b(same:m*p+a=m*q+b)(l:a<m)(r:b<m):p=q /\ a=b.
Proof. destruct(Nat.lt_trichotomy p q)as[lt|[eq|gt]];[nia|subst;lia|nia]. Qed.
Lemma lap x m k (positive:0<m):(x+k*m)mod m=x mod m.
Proof.
 pose proof(Nat.div_mod x m ltac:(lia)).
 symmetry;apply(Nat.mod_unique _ _ (x/m+k));[apply Nat.mod_upper_bound;lia|nia].
Qed.
Theorem phase x b q:(x+b*q) mod (2*b)=(x+b*(q mod 2)) mod (2*b).
Proof.
 destruct(Nat.eq_dec b 0)as[->|pos];[reflexivity|].
 pose proof(Nat.div_mod q 2 ltac:(lia)).
 replace (x+b*q)with ((x+b*(q mod 2))+q/2*(2*b))by nia.
 apply lap;lia.
Qed.
Theorem evenSize L t:marks L(2*t)=2*(L-t)*t.
Proof.
 unfold marks. replace (2*t*(2*t))with (2*t*t*2) by nia.
 rewrite Nat.div_mul by lia. rewrite Nat.mul_sub_distr_l,Nat.mul_sub_distr_r;nia.
Qed.
Theorem bandFits L t(pos:0<t)(cap:2*t<=L)x y:band L t x y<marks L(2*t).
Proof.
 rewrite evenSize;unfold band. pose proof(Nat.mod_upper_bound y t ltac:(lia)).
 pose proof(Nat.mod_upper_bound (x+(L-t)*(y/t))(2*(L-t))ltac:(lia));nia.
Qed.
Lemma rowPair t y v(same:y mod t=v mod t)(short:gap y v<2*t)(le:y<=v):
 y=v \/ v=y+t.
Proof.
 unfold gap in short.
 pose proof(Nat.div_mod y t ltac:(lia)). pose proof(Nat.div_mod v t ltac:(lia)).
 assert(bound:y/t<=v/t<y/t+2)by nia.
 destruct(Nat.eq_dec (v/t)(y/t))as[e|ne].
 - left;rewrite e in *;lia.
 - right. assert(v/t=y/t+1)by lia. nia.
Qed.
Theorem bandSafe L t x y u v(pos:0<t)(cap:2*t<=L)(le:y<=v)
 (short:gap y v<2*t)(nearby:gap x u+gap y v<L)(same:band L t x y=band L t u v):
 x=u /\ y=v.
Proof.
 unfold band in same.
 destruct(uniqueSlot _ _ _ _ _ same (Nat.mod_upper_bound _ (2*(L-t)) ltac:(lia))
  (Nat.mod_upper_bound _ (2*(L-t)) ltac:(lia)))as[equal ins].
 destruct(rowPair _ _ _ equal short le)as[h|h];subst v.
 - pose proof(closeMod (2*(L-t)) (x+(L-t)*(y/t)) (u+(L-t)*(y/t)) ltac:(unfold gap in *;lia) ins);lia.
 - replace ((y+t)/t) with (y/t+1) in ins.
   + rewrite Nat.mul_add_distr_l,Nat.mul_1_r in ins. unfold gap in nearby.
     exfalso. revert ins. apply noWrap;lia.
   + replace (y+t)with(y+1*t)by lia;rewrite Nat.div_add by lia;lia.
Qed.

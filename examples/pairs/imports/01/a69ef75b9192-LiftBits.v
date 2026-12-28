(* Integer congruences for the supplied square readings of #053.
   Exponents are nonnegative binary integers, indices are naturals. *)
From Stdlib Require Import ZArith Lia.
Require PolynomialRows SplitRows.
Open Scope Z_scope.

Definition same (p x y:Z) := (2^p | x-y).
Lemma refl p x : same p x x.
Proof. unfold same. rewrite Z.sub_diag. apply Z.divide_0_r. Qed.
Lemma rev p x y : same p x y -> same p y x.
Proof. intros [t h]. exists (-t). nia. Qed.
Lemma chain p x y z : same p x y -> same p y z -> same p x z.
Proof. intros [r e] [s f]. exists (r+s);nia. Qed.
Lemma plus p x y z w : same p x y -> same p z w -> same p (x+z) (y+w).
Proof. intros [r e] [s f]. exists (r+s);nia. Qed.
Lemma mul p x y z w : same p x y -> same p z w -> same p (x*z) (y*w).
Proof.
  intros [r e] [s f]. exists (r*z+s*y).
  replace (x*z-y*w) with ((x-y)*z+(z-w)*y) by ring. rewrite e,f. ring.
Qed.
Lemma lower p q x y (lo:0<=p<=q) : same q x y -> same p x y.
Proof.
  unfold same. apply Z.divide_trans. replace q with (p+(q-p)) by lia.
  rewrite Z.pow_add_r by lia. apply Z.divide_factor_l.
Qed.
Lemma scale p q x y (lo:0<=p) (hi:0<=q) :
    same (p+q) (2^p*x) (2^p*y) <-> same q x y.
Proof.
  unfold same. rewrite Z.pow_add_r,<-Z.mul_sub_distr_l by lia.
  apply Z.mul_divide_cancel_l. pose proof (Z.pow_pos_nonneg 2 p ltac:(lia) lo). lia.
Qed.
Lemma mod_iff p x y (lo:0<=p) : same p x y <-> x mod 2^p=y mod 2^p.
Proof.
  unfold same. assert (nz:2^p<>0) by (pose proof (Z.pow_pos_nonneg 2 p ltac:(lia) lo);lia).
  split.
  - intros [t h]. replace x with (y+t*2^p) by lia. now rewrite Z.mod_add.
  - intro e. apply Z.mod_divide;[assumption|].
    rewrite Zminus_mod,e,Z.sub_diag. now apply Z.mod_0_l.
Qed.

Lemma ind0 (P:Z->Prop) : P 0 -> (forall j,0<=j -> P j -> P (j+1)) ->
    forall j,0<=j -> P j.
Proof.
  intros base next j pos. rewrite <-(Z2Nat.id j pos).
  induction (Z.to_nat j);[assumption|]. rewrite Nat2Z.inj_succ.
  apply next;[lia|assumption].
Qed.
Lemma power p x y (h:same p x y) k (pos:0<=k) : same p (x^k) (y^k).
Proof.
  revert k pos. apply ind0;[apply refl|].
  intros j l u. rewrite !Z.pow_add_r by lia. rewrite !Z.pow_1_r. now apply mul.
Qed.
Lemma strip p x y (pos:0<=p) (odd:x mod 2=1) (h:(2^p|x*y)) : (2^p|y).
Proof.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  replace x with (2*(x/2)+1) in h by lia.
  rewrite <-(Z2Nat.id p pos) in *.
  exact (SplitRows.discard _ _ _ h).
Qed.
Lemma cancel p u x y (pos:0<=p) (odd:u mod 2=1) (h:same p (x*u) (y*u)) :
    same p x y.
Proof.
  apply (strip p u _ pos odd). replace (u*(x-y)) with (x*u-y*u) by ring. exact h.
Qed.
Lemma unsquare p x y (pos:0<=p) (a:x mod 4=1) (b:y mod 4=1)
    (h:same (p+1) (x^2) (y^2)) : same p x y.
Proof.
  set (u:=(x+y)/2).
  assert (eq:x+y=2*u /\ u mod 2=1).
  { pose proof (Z.div_mod x 4 ltac:(lia)).
    pose proof (Z.div_mod y 4 ltac:(lia)).
    assert (r:x+y=4*(x/4+y/4)+2) by lia.
    assert (d:u=(x/4+y/4)*2+1).
    { unfold u. symmetry. apply Z.div_unique with (r:=0);lia. }
    split;[lia|]. rewrite d. rewrite Z.add_comm,Z.mod_add by lia. reflexivity. }
  apply (strip p u _ pos (proj2 eq)).
  unfold same in h. rewrite Z.pow_add_r in h by lia. change (2^p*2|x^2-y^2) in h.
  apply (proj1 (Z.mul_divide_cancel_r _ _ 2 ltac:(lia))).
  replace (u*(x-y)*2) with (x^2-y^2) by nia. exact h.
Qed.

Lemma quarter t (pos:0<=t) : (25^t) mod 4=1.
Proof.
  assert (e:same 2 25 1) by (exists 6;reflexivity).
  pose proof (power _ _ _ e _ pos) as h. apply mod_iff in h;[|lia].
  rewrite Z.pow_1_l in h by lia. exact h.
Qed.
Lemma low_bit t (pos:0<=t) : (25^t) mod 16 = 1+8*(t mod 2).
Proof.
  pose proof (Z.div_mod t 2 ltac:(lia)) as h.
  pose proof (Z.mod_pos_bound t 2 ltac:(lia)) as cut.
  assert (sig:same 4 (25^2) 1) by (exists 39;reflexivity).
  pose proof (power _ _ _ sig (t/2) ltac:(lia)) as r.
  rewrite Z.pow_1_l in r by lia. apply mod_iff in r;[|lia].
  rewrite h at 1. rewrite Z.pow_add_r,Z.pow_mul_r by lia.
  change (2^4) with 16 in r. rewrite Z.mul_mod,r by lia.
  destruct (Z.eq_dec (t mod 2) 0) as [q|q];[rewrite q|replace (t mod 2) with 1 by lia];reflexivity.
Qed.

Theorem compare_tags p (pos:0<=p) : forall x y,0<=x -> 0<=y ->
    same (p+3) (25^x) (25^y) -> same p x y.
Proof.
  revert p pos. refine (ind0 (fun j=>forall x y,0<=x -> 0<=y ->
    same (j+3) (25^x) (25^y) -> same j x y) _ _).
  - intros x y _ _ _. exists (x-y). change (x-y=(x-y)*1). ring.
  - intros j l ih x y hx hy h.
    pose proof (lower 4 (j+1+3) _ _ ltac:(lia) h) as low.
    apply mod_iff in low;[|lia]. change (2^4) with 16 in low.
    rewrite (low_bit _ hx),(low_bit _ hy) in low.
    assert (samebit:x mod 2=y mod 2) by lia.
    pose proof (Z.div_mod x 2 ltac:(lia)) as A.
    pose proof (Z.div_mod y 2 ltac:(lia)) as B.
    pose proof (Z.mod_pos_bound x 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound y 2 ltac:(lia)).
    assert (a:0<=x/2) by lia. assert (b:0<=y/2) by lia.
    assert (m:0<=y mod 2) by lia.
    rewrite A in h at 1. rewrite B in h at 1.
    rewrite samebit in h.
    replace (2*(x/2)) with ((x/2)*2) in h by ring.
    replace (2*(y/2)) with ((y/2)*2) in h by ring.
    rewrite !Z.pow_add_r,!Z.pow_mul_r in h by lia.
    assert (odd:(25^(y mod 2)) mod 2=1) by
      (destruct (Z.eq_dec (y mod 2) 0);[rewrite e|replace (y mod 2) with 1 by lia];reflexivity).
    pose proof (cancel (j+1+3) _ _ _ ltac:(lia) odd h) as pair.
    replace (j+1+3) with (j+3+1) in pair by lia.
    pose proof (unsquare (j+3) _ _ ltac:(lia) (quarter _ a) (quarter _ b) pair) as small.
    destruct (ih _ _ a b small) as [z eq].
    exists z. rewrite Z.pow_add_r by lia. change (x-y=z*(2^j*2)). nia.
Qed.

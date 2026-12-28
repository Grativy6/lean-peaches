(* Lift a moving quotient one bit at a time. A q-bit ending qualifies
   when it has arbitrarily accurate ordinary nonnegative witnesses. *)
From Stdlib Require Import ZArith Arith Lia Ring.
Require Import PolynomialRows SplitRows ScaledRows WordScale RawPrefix FourSites.
Open Scope Z_scope.

Lemma mod_equal q x y : x mod bits q=y mod bits q <-> (bits q|x-y).
Proof.
  split.
  - intro H;exists (x/bits q-y/bits q).
    rewrite !Z.mod_eq in H by apply nonzero. nia.
  - intros [z Z0]. replace x with (y+z*bits q) by lia.
    apply Z.mod_add,nonzero.
Qed.
Lemma view_more q d x : (d<=q)%nat -> (x mod bits q) mod bits d=x mod bits d.
Proof.
  intro L;apply mod_equal. apply (lower _ q _ L).
  rewrite Z.mod_eq by apply nonzero;exists (-(x/bits q));ring.
Qed.
Lemma word_bounds q x : 0<=x mod bits q<bits q.
Proof. apply Z.mod_pos_bound,positive. Qed.

Lemma never r f : slope r false f -> forall t, ~(bits (S r)|f t).
Proof.
  intros F t [m M]. destruct (at_zero _ _ _ F t) as [z [E U]], (U eq_refl) as [u V].
  rewrite twice,E,V in M.
  assert (Z0:1+2*u=m*2).
  { apply (Z.mul_reg_l _ _ (bits r));[apply nonzero|rewrite M;ring]. }
  lia.
Qed.

Lemma lift r f : slope r true f -> forall p, exists t,0<=t /\ (bits (r+p)|f t).
Proof.
  intro F;induction p.
  - rewrite Nat.add_0_r. exists 0;split;[lia|exact (proj1 (deep_slope _ _ _ F))].
  - destruct IHp as [u [P [a A]]]. rewrite Nat.add_succ_r,twice.
    pose proof (Z.div_mod a 2 ltac:(lia)) as N.
    pose proof (Z.mod_pos_bound a 2 ltac:(lia)) as B.
    destruct (Z.eq_dec (a mod 2) 0) as [E|E].
    + exists u;split;[lia|]. exists (a/2). rewrite A. nia.
    + exists (u+bits p);split;[pose proof (positive p);lia|].
      destruct (proj2 F u (bits p)) as [w W]. cbn [digit] in W.
      exists (a/2+1+w). rewrite concat in A|-*. replace (f (u+bits p)) with (f (u+bits p)-f u+f u) by ring. rewrite W,A. replace a with (2*(a/2)+1) at 1 by lia;ring.
Qed.

Lemma unique r f p t u : slope r true f ->
    (bits (r+p)|f t) -> (bits (r+p)|f u) -> (bits p|t-u).
Proof.
  intros F [a A] [b B]. destruct (proj2 F u (t-u)) as [w W].
  cbn [digit] in W. replace (u+(t-u)) with t in W by ring.
  rewrite A,B,concat in W. apply (discard p w).
  exists (a-b). apply (Z.mul_reg_l _ _ (bits r));[apply nonzero|].
  transitivity (bits r*(t-u)*(1+2*w));[ring|rewrite <-W;ring].
Qed.

Definition seen k q z := forall m,exists n,
    0<=n /\ n mod bits q=z /\ (bits m|prefix k k n).
Lemma seen_iff k q z : seen k q z <->
  0<=z /\ reaches k q (Z.to_nat z).
Proof.
  split.
  - intro H;split.
    + destruct (H O) as [n [_ [<- _]]];apply word_bounds.
    + intro m;destruct (H m) as [n [N [<- P]]].
      exists (Z.to_nat n);split.
      * apply Nat2Z.inj. rewrite Nat2Z.inj_mod,Nat2Z.inj_pow,!Z2Nat.id by
            (try assumption;apply word_bounds). reflexivity.
      * rewrite Z2Nat.id by lia. now apply top_bits.
  - intros [R H] m. destruct (H m) as [n [N P]]. exists (Z.of_nat n).
    split;[lia|]. split;[|now apply top_bits].
    apply (f_equal Z.of_nat) in N.
    rewrite Nat2Z.inj_mod,Nat2Z.inj_pow,Z2Nat.id in N by lia. exact N.
Qed.
Lemma seen_range k q z : seen k q z -> 0<=z<bits q.
Proof. intro H. destruct (H O) as [n [_ [<- _]]];apply word_bounds. Qed.
Lemma down k q z d : seen k q z -> (d<=q)%nat -> seen k d (z mod bits d).
Proof.
  intros S0 E m. destruct (S0 m) as [n [P [<- W]]].
  exists n;rewrite view_more by lia;auto.
Qed.

Lemma use_word y H n : n mod bits H=y -> n=y+bits H*(n/bits H).
Proof. intro Y;pose proof (Z.div_mod n (bits H) (nonzero H)) as E;rewrite Y in E;lia. Qed.

Lemma shadow k H y r p t n : slope r true (disk (prefix k k) y H) ->
   (bits (r+p)|prefix k k (y+bits H*t)) ->
   n mod bits H=y -> (bits (r+p)|prefix k k n) ->
   n mod bits p=(y+bits H*t) mod bits p.
Proof.
  intros F T Y N;pose proof (use_word _ _ _ Y) as L.
  rewrite L in N at 1. apply mod_equal.
  destruct (unique _ _ p (n/bits H) t F N T) as [a A].
  exists (bits H*a). rewrite L at 1.
  replace (y+bits H*(n/bits H)-(y+bits H*t)) with (bits H*(n/bits H-t)) by ring.
  rewrite A;ring.
Qed.

Theorem one_word k H y r q :
   (H<=q)%nat -> 0<=y<bits H -> slope r true (disk (prefix k k) y H) ->
   exists z, seen k q z /\ z mod bits H=y /\
      forall w,seen k q w -> w mod bits H=y -> w=z.
Proof.
  intros L Y F. destruct (lift _ _ F q) as [t [P D]].
  exists ((y+bits H*t) mod bits q).
  assert (step:forall u, (y+bits H*u) mod bits H=y).
  { intro u;rewrite Z.mul_comm,Z.mod_add by apply nonzero;now apply Z.mod_small. }
  split.
  - intro m. destruct (lift _ _ F (q+m)%nat) as [s [S0 E]].
    exists (y+bits H*s);split;[pose proof (positive H);nia|]. split.
    + eapply shadow;[exact F|exact D|apply step|].
      apply (lower (r+q) (r+(q+m)) _ ltac:(lia));exact E.
    + apply (lower m (r+(q+m)) _ ltac:(lia));exact E.
  - split;[rewrite view_more by lia;apply step|].
    intros w G W. destruct (G (r+q)%nat) as [n [_ [<- N]]].
    rewrite view_more in W by lia;exact (shadow _ _ _ _ _ _ _ F D W N).
Qed.

Theorem which_word k H y r b : 0<=y<bits H ->
  slope r b (disk (prefix k k) y H) -> (seen k H y <-> b=true).
Proof.
  intros Y F;destruct b.
  - destruct (one_word _ _ _ _ H (le_n _) Y F) as [z [Z0 [E _]]].
    rewrite Z.mod_small in E by exact (seen_range _ _ _ Z0). now subst z.
  - split;[|discriminate]. intro T.
    destruct (T (S r)) as [n [_ [L D]]].
    exfalso;apply (never _ _ F (n/bits H));unfold disk;rewrite <- (use_word _ _ _ L);exact D.
Qed.

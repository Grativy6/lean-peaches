(* Width by removing one mixed class and one degree together.
   A threshold h distinguishes two values in the same class.
   The second value may be zero. No division by that value is used. *)
From Stdlib Require Import ZArith Arith List Lia Sorting.Permutation.
Require Import PolynomialRows SplitRows.
Import ListNotations.
Open Scope Z_scope.

Lemma divides_depth x h : x<>0 -> ((bits h|x) <-> (h<=depth x)%nat).
Proof.
  intro N. destruct (extract x N) as [u U].
  split.
  - intro T. assert (B:(bits (S (depth x))|x) -> False).
    { rewrite twice. intros [m H].
      assert (2*u+1=m*2).
      { apply (proj1 (Z.mul_cancel_l _ _ (bits (depth x)) (nonzero _))). replace (bits (depth x)*(m*2)) with (m*(2*bits (depth x))) by ring. congruence. }
      lia. }
    destruct (le_dec h (depth x));[easy|]. exfalso. apply B. apply (lower _ h);[lia|easy].
  - intro L. apply (lower _ (depth x));[easy|]. exists (2*u+1).
    rewrite U at 1. ring.
Qed.
Lemma exact_pow h u : depth (bits h*(2*u+1))=h.
Proof.
  set (x:=bits h*(2*u+1)).
  assert (N:x<>0) by (unfold x;intro K;apply Z.mul_eq_0 in K;pose proof (nonzero h);lia).
  assert (A:(h<=depth x)%nat).
  { apply divides_depth;[easy|]. exists (2*u+1);unfold x;ring. }
  destruct (le_dec (S h) (depth x)) as [E|E];[|lia].
  apply (proj2 (divides_depth x _ N)) in E. rewrite twice in E. destruct E as [v V].
  assert (2*u+1=v*2).
  { apply (proj1 (Z.mul_cancel_l _ _ (bits h) (nonzero _))). unfold x in V;rewrite V;ring. }
  lia.
Qed.
Lemma product_depth x y : x<>0 -> y<>0 -> depth (x*y)=(depth x+depth y)%nat.
Proof.
  intros N M. destruct (extract _ N) as [a A],(extract _ M) as [b B].
  replace (x*y) with (bits (depth x+depth y)*(2*(2*a*b+a+b)+1)).
  - apply exact_pow.
  - rewrite concat. rewrite A at 2. rewrite B at 2. ring.
Qed.
Lemma same_class x y d :
   (bits d| Z.of_nat x-Z.of_nat y) <-> (x mod 2^d=y mod 2^d)%nat.
Proof.
  split.
  - intros [v V]. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod,!Nat2Z.inj_pow.
    change (Z.of_nat x mod bits d=Z.of_nat y mod bits d).
    replace (Z.of_nat x) with (Z.of_nat y+v*bits d) by lia.
    apply Z_mod_plus_full.
  - intro E. apply (f_equal Z.of_nat) in E. rewrite !Nat2Z.inj_mod,!Nat2Z.inj_pow in E.
    apply Z.mod_divide;[apply nonzero|]. rewrite Zminus_mod.
    change (Z.of_nat x mod bits d=Z.of_nat y mod bits d) in E.
    rewrite E,Z.sub_diag. apply Z.mod_0_l,nonzero.
Qed.
Lemma neighbors x y z d :
   (x mod 2^d=y mod 2^d)%nat -> (x mod 2^d<>z mod 2^d)%nat ->
   depth (Z.of_nat x-Z.of_nat z)=depth (Z.of_nat y-Z.of_nat z).
Proof.
  intros X Y. apply same_class in X.
  assert (C:~(bits d|Z.of_nat x-Z.of_nat z)) by (rewrite same_class;exact Y).
  assert (D:~(bits d|Z.of_nat y-Z.of_nat z)).
  { rewrite same_class. apply same_class in X. congruence. }
  destruct (far _ _ C) as [A L],(far _ _ D) as [B M].
  apply Nat.le_antisymm.
  - apply (proj1 (divides_depth _ _ B)).
    replace (Z.of_nat y-Z.of_nat z) with ((Z.of_nat x-Z.of_nat z)-(Z.of_nat x-Z.of_nat y)) by ring.
    apply Z.divide_sub_r;[apply divides_depth;easy|apply (lower _ d);[lia|easy]].
  - apply (proj1 (divides_depth _ _ A)).
    replace (Z.of_nat x-Z.of_nat z) with ((Z.of_nat y-Z.of_nat z)+(Z.of_nat x-Z.of_nat y)) by ring.
    apply Z.divide_add_r;[apply divides_depth;easy|apply (lower _ d);[lia|easy]].
Qed.

Definition crosses (p:Z->Z) (d r h:nat) := exists x y:nat,
  (x mod 2^d=r)%nat /\ (y mod 2^d=r)%nat /\
  ~(bits (S h)|p (Z.of_nat x)) /\ (bits (S h)|p (Z.of_nat y)).

(* Pick the deepest high end as pivot. Subtraction preserves every
   other threshold. Division removes the same number of low digits
   from both sides of each remaining comparison. *)
Lemma remove p q (d z r h:nat) :
  (forall x,p x-p (Z.of_nat z)=(x-Z.of_nat z)*q x) ->
  (z mod 2^d<>r)%nat -> (bits (S h)|p (Z.of_nat z)) ->
  crosses p d r h -> exists j,crosses q d r j.
Proof.
  intros F Z U [x [y [A [B [C D]]]]].
  set (a:=Z.of_nat x - Z.of_nat z).
  set (b:=Z.of_nat y - Z.of_nat z).
  assert (Y:b<>0) by (unfold b;intro E;assert (y=z) by lia;congruence).
  assert (X:a<>0) by (unfold a;intro E;assert (x=z) by lia;congruence).
  assert (G:depth a=depth b) by (apply (neighbors _ _ _ d);congruence).
  assert (V:~(bits (S h)|a*q (Z.of_nat x))).
  { unfold a. rewrite <-F. intro H. apply C.
    replace (p (Z.of_nat x)) with ((p (Z.of_nat x)-p (Z.of_nat z))+p (Z.of_nat z)) by ring.
    now apply Z.divide_add_r. }
  assert (K:(depth a<=h)%nat).
  { destruct (le_dec (S h) (depth a));[exfalso|lia]. apply V.
    apply Z.divide_mul_l. apply divides_depth;easy. }
  exists (h-depth a)%nat,x,y. split;[easy|]. split;[easy|]. split.
  - intro T. apply V.
    replace (S h) with (depth a+S (h-depth a))%nat by lia. rewrite concat.
    destruct (proj2 (divides_depth _ _ X) (Nat.le_refl _)) as [u H].
    destruct T as [v J]. exists (u*v). rewrite H at 1. rewrite J. ring.
  - apply (strip b _ _ (S h) Y);[lia|]. unfold b. rewrite <-F. now apply Z.divide_sub_r.
Qed.

Lemma highest (P:nat->nat->Prop) rs :
   (forall r,In r rs -> exists h,P r h) -> rs<>[] ->
   exists m h, In m rs /\ P m h /\
     forall r,In r rs -> exists i,(i<=h)%nat /\ P r i.
Proof.
  induction rs as [|a rs I];intros A N;[easy|].
  destruct (A a (or_introl eq_refl)) as [j J].
  destruct rs as [|b rs].
  - exists a,j. split;[now left|]. split;[easy|].
    intros r [<-|E];[exists j;auto|easy].
  - destruct (I ltac:(intros;apply A;now right) ltac:(discriminate)) as [m [h [B [C D]]]].
    destruct (le_dec j h) as [L|L].
    + exists m,h. split;[now right|]. split;[easy|].
      intros r [<-|E];[exists j;auto|now apply D].
    + exists a,j. split;[now left|]. split;[easy|].
      intros r [<-|E];[exists j;auto|]. destruct (D r E) as [i [l p]].
      exists i. split;[lia|exact p].
Qed.

Theorem bound k d :
  forall a b c p,grade k a b c p -> forall rs:list nat,NoDup rs ->
   (forall r,In r rs -> exists h,crosses p d r h) -> (length rs<=k)%nat.
Proof.
  induction k;intros a b c p T rs N A.
  - destruct rs as [|r rs];[easy|].
    destruct (A r (or_introl eq_refl)) as [h [x [y [_ [_ [U V]]]]]].
    change (forall x,p x=a) in T. rewrite T in U,V. contradiction.
  - destruct (list_eq_dec Nat.eq_dec rs []) as [->|L];[cbn;lia|].
    destruct (highest (crosses p d) rs A L) as [m [h [M [[x [z [_ [Z [_ U]]]]] P]]]].
    destruct (in_split _ _ M) as [l [r E]]. rewrite E in N,A,P|-*.
    destruct (proj2 (proj2 T) (Z.of_nat z)) as [q [G H]].
    apply NoDup_remove in N. destruct N as [N V].
    assert (B:forall t,In t (l++r) -> exists j,crosses q d t j).
    { intros t W. assert (Y:t<>m) by (intro;subst;contradiction).
      assert (J:In t (l++m::r)).
      { apply in_app_iff in W. apply in_app_iff. destruct W;[now left|right;now right]. }
      destruct (P t J) as [i [K R]].
      apply (remove p q d z t i H ltac:(congruence));[apply (lower _ (S h));[lia|exact U]|exact R]. }
    specialize (IHk _ _ _ _ G _ N B).
    rewrite length_app in IHk|-*. cbn [length]. lia.
Qed.

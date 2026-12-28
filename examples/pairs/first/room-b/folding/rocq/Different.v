(* The three observations encoded together. At address 10 the table
   used here is established for the original polynomials on the Lean side. *)
From Stdlib Require Import Arith PeanoNat ZArith Bool Lia.
Require Import FoldBack MeetingBits.

Inductive reading := quiet | losesTwo | sent.
Definition report (x d:nat) :=
  if d=?7 then
    let z:=x mod 128 in
    if (z=?78)||(z=?59) then sent
    else if ((z mod 32)=?14)||((z mod 32)=?27) then losesTwo else quiet
  else quiet.
Definition safe u v :=
  forall x y,x mod 2^u=78 mod 2^u -> y mod 2^v=59 mod 2^v ->
  forall d,4<=d->report x d=report y d.

Lemma report_price u v : safe u v <-> 7<=u /\ 7<=v.
Proof.
  split.
  - intro ok. split.
    + destruct (le_dec 7 u);[assumption|].
      pose proof (ok 14 59 (low 6 u 14 78 ltac:(reflexivity) ltac:(lia)) eq_refl 7 ltac:(lia)) as bad.
      vm_compute in bad. discriminate.
    + destruct (le_dec 7 v);[assumption|].
      pose proof (ok 78 123 eq_refl (low 6 v 123 59 ltac:(reflexivity) ltac:(lia)) 7 ltac:(lia)) as bad.
      vm_compute in bad. discriminate.
  - intros [p q] x y a b d _.
    pose proof (low _ _ _ _ a p) as ex.
    pose proof (low _ _ _ _ b q) as ey.
    change (x mod 128=78) in ex. change (y mod 128=59) in ey.
    unfold report. rewrite ex,ey. reflexivity.
Qed.

Lemma codes a b x y (e:code a 0 x) (o:code b 1 y) : x mod 128=78 /\ y mod 128=59.
Proof.
  split.
  - apply Nat2Z.inj. change (Z.of_nat (x mod 2^7)=78%Z).
    rewrite (reduce19 7 x ltac:(lia)),(proj2 e).
    destruct e as [[ -> | [ -> | -> ] ] _];reflexivity.
  - apply Nat2Z.inj. change (Z.of_nat (y mod 2^7)=59%Z).
    rewrite (reduce19 7 y ltac:(lia)),(proj2 o).
    destruct o as [[ -> | [ -> | -> ] ] _];reflexivity.
Qed.

Theorem agreement_after a b x y d (e:code a 0 x) (o:code b 1 y) (high:10<d) :
    report x d=report y d /\ ~exists A, compatible A d x y.
Proof.
  split.
  - destruct (codes _ _ _ _ e o) as [i j].
    apply (proj2 (report_price 7 7) ltac:(lia) x y i j d);lia.
  - intros [A h].
    pose proof (proj1 (window _ _ _ _ A d e o) h). pose proof (limits a b). lia.
Qed.

Definition identical (n:nat) (x y:Z) := (x mod 2^Z.of_nat n=y mod 2^Z.of_nat n)%Z.
Definition decodes u v :=
    forall a b c e,family a->family b->family c->family e->
    identical u (start a 0) (start c 0)->identical v (start b 1) (start e 1)->
    last a b=last c e.

Lemma trim i j x y (h:identical i x y) (le:j<=i) : identical j x y.
Proof.
  unfold identical in *.
  assert (f:forall z:Z, (z mod 2^Z.of_nat j=z mod 2^Z.of_nat i mod 2^Z.of_nat j)%Z).
  { intro z. set (d:=(2^Z.of_nat i)%Z).
    pose proof (Z.div_mod z d ltac:(unfold d;apply Z.pow_nonzero;lia)) as eq.
    assert (factor:(d=2^(Z.of_nat i-Z.of_nat j)*2^Z.of_nat j)%Z).
    { rewrite <-Z.pow_add_r by lia. rewrite Z.sub_add. reflexivity. }
    replace z with (z mod d+(z/d*2^(Z.of_nat i-Z.of_nat j))*2^Z.of_nat j)%Z at 1
      by (rewrite <-Z.mul_assoc,<-factor;nia).
    rewrite Z.mod_add by (apply Z.pow_nonzero;lia). reflexivity. }
  rewrite f,h,<-f. reflexivity.
Qed.

Lemma distinct a c (u:family a) (v:family c) (eq:identical 10 (start a 0) (start c 0)) : a=c.
Proof.
  destruct u as [ -> | [ -> | -> ] ],v as [ -> | [ -> | -> ] ];
    first [reflexivity|vm_compute in eq;discriminate].
Qed.

Lemma odd b e (u:family b) (v:family e) (eq:identical 8 (start b 1) (start e 1)) :
    (b=?394)=(e=?394).
Proof.
  destruct u as [ -> | [ -> | -> ] ],v as [ -> | [ -> | -> ] ];
    first [reflexivity|vm_compute in eq;discriminate].
Qed.

Theorem prefix_price u v : decodes u v <-> 10<=u /\ 8<=v.
Proof.
  assert (a:family 138) by (unfold family;auto).
  assert (b:family 394) by (unfold family;auto).
  assert (c:family 650) by (unfold family;auto).
  split.
  - intro h. split.
    + destruct (le_dec 10 u);[assumption|].
      pose proof (h _ _ _ _ a b c b (trim 9 u (start 138 0) (start 650 0) eq_refl ltac:(lia)) eq_refl) as bad.
      vm_compute in bad;discriminate.
    + destruct (le_dec 8 v);[assumption|].
      pose proof (h _ _ _ _ a a a b eq_refl (trim 7 v (start 138 1) (start 394 1) eq_refl ltac:(lia))) as bad.
      vm_compute in bad;discriminate.
  - intros [l r] i j k n fi fj fk fn p q.
    pose proof (distinct _ _ fi fk (trim _ _ _ _ p l)) as ->.
    pose proof (odd _ _ fj fn (trim _ _ _ _ q r)) as e.
    unfold last. rewrite e. reflexivity.
Qed.

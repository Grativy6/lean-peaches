From Stdlib Require Import Arith PeanoNat ZArith Lia Bool.
Require Import FoldBack MeetingBits.
Open Scope nat_scope.

Definition shared a r n :=
  if r=?0 then (if a=?138 then n+4 else n+1) else n.
Definition rate a r : Z :=
  if r=?0 then (if a=?138 then 2%Z else (-1)%Z) else (-2)%Z.
Definition ample n w :=
  exists c d, 2*n+16<=c /\ 2*d<=c+2 /\ 2<=w /\ w-2=c-d.
Definition signal a n r x y w v :=
  family a /\ r<2 /\ 40<=n /\ ample n w /\ ample n v /\
  exists P:Z->nat->nat->Prop,
  (forall h i j,P h i j->P h j i) /\
  (forall h i j k,P h i j->P h j k->P h i k) /\
  (forall g h i j,(g<=h)%Z->P h i j->P g i j) /\
  P (Z.of_nat w-2)%Z 1 0 /\ P (Z.of_nat v-2)%Z 4 0 /\
  P (Z.of_nat n+3)%Z 3 2 /\
  (forall h,P h 1 2 <-> (h<=Z.of_nat n+rate a r)%Z) /\
  forall e,1<=e->(P (Z.of_nat e-2)%Z 3 4 <-> y mod 2^e=x mod 2^e).
Definition agree x y d := x mod 2^d=y mod 2^d /\ x mod 2^(d+1)<>y mod 2^(d+1).

Theorem boundary a n r x y w v (read:signal a n r x y w v) :
    shared a r n<w /\ shared a r n<v /\ agree x y (shared a r n).
Proof.
  destruct read as [_ [_ [old [l [u [P [swap [step [reduce [i [j [p [fee equiv]]]]]]]]]]]]].
  destruct l as [c [d [h1 [h2 [h3 h4]]]]], u as [c' [d' [q1 [q2 [q3 q4]]]]].
  assert (price:(Z.of_nat (shared a r n)=Z.of_nat n+rate a r+2)%Z /\ n<=shared a r n<=n+4).
  { unfold shared,rate. destruct (r=?0),(a=?138);lia. }
  assert (link:forall h,(h<=Z.of_nat n+3)%Z ->
        P h 3 4 <-> (h<=Z.of_nat n+rate a r)%Z).
  { intros h bound.
    pose proof (reduce h (Z.of_nat w-2)%Z 1 0 ltac:(lia) i) as s.
    pose proof (reduce h (Z.of_nat v-2)%Z 4 0 ltac:(lia) j) as t.
    pose proof (reduce h _ _ _ bound p) as z.
    pose proof (step h _ _ _ s (swap h _ _ t)) as joint.
    split.
    - intro m. apply (proj1 (fee h)). exact (step h _ _ _ (step h _ _ _ joint (swap h _ _ m)) z).
    - intro m. exact (step h _ _ _ (step h _ _ _ z (swap h _ _ (proj2 (fee h) m))) joint). }
  split;[lia|split;[lia|]]. unfold agree.
  split.
  - symmetry. apply (proj1 (equiv (shared a r n) ltac:(lia))).
    apply (proj2 (link (Z.of_nat (shared a r n)-2)%Z ltac:(lia))). lia.
  - intro eq.
    pose proof (proj1 (link (Z.of_nat (shared a r n+1)-2)%Z ltac:(lia))
      (proj2 (equiv (shared a r n+1) ltac:(lia)) (eq_sym eq))). lia.
Qed.

Lemma chain x y z i j (h:agree x y i) (g:agree y z j) (l:i<j) : agree x z i.
Proof.
  destruct h as [a b], g as [u _]. split.
  - rewrite a. eapply low;[exact u|lia].
  - intro eq. apply b. rewrite eq. symmetry. eapply low;[exact u|lia].
Qed.

Lemma traded a d x y z j (move:agree x y j) (fresh:paired a (j+1) y z) :
    paired a d x z <-> d<=j.
Proof.
  split.
  - intro h. destruct (le_dec d j);[assumption|exfalso].
    assert (higher:paired a (j+1) x z) by (eapply low;[exact h|lia]).
    apply (proj2 move).
    exact (partner _ _ _ _ _ (flip _ _ _ _ higher) (flip _ _ _ _ fresh)).
  - intro bound.
    pose proof (low _ d _ _ (proj1 move) bound) as eq.
    assert (p:paired a d y z) by (eapply low;[exact fresh|lia]).
    unfold paired in p|-*. rewrite Nat.Div0.add_mod,eq. rewrite <-Nat.Div0.add_mod. exact p.
Qed.

Definition headAt a n := 2^n-2^40+a.
Lemma fitting a m d (f:family a) (old:40<m) :
    headAt a m<2^d <-> m<=d.
Proof.
  unfold headAt.
  assert (big:2^40<=2^(m-1)) by (apply Nat.pow_le_mono_r;lia).
  assert (tiny:a<2^40).
  { pose proof (Nat.pow_le_mono_r 2 10 40 ltac:(lia) ltac:(lia)).
    change (2^10) with 1024 in *. unfold family in f. lia. }
  assert (step:2^m=2*2^(m-1)).
  { rewrite <-Nat.pow_succ_r'. f_equal;lia. }
  split.
  - intro lt. destruct (le_dec m d);[auto|].
    pose proof (Nat.pow_le_mono_r 2 d (m-1) ltac:(lia) ltac:(lia)). lia.
  - intro p. pose proof (Nat.pow_le_mono_r 2 m d ltac:(lia) p). lia.
Qed.

Theorem stale a m j x y z d (f:family a) (later:40<m)
    (moved:agree x y j) (fresh:paired (headAt a m) (j+1) y z) :
    headAt a m<2^d /\ paired (headAt a m) d x z <-> m<=d /\ d<=j.
Proof. rewrite (fitting _ _ _ f later), (traded _ _ _ _ _ _ moved fresh). reflexivity. Qed.

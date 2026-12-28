From Stdlib Require Import ZArith Lia.
Require Import SevenDesk.
Require CutPairs.
Open Scope Z_scope.

Definition good (a b c d:Z) :=
  a<>0 /\ b<>0 /\ c<>0 /\ d<>0 /\ a+b<>0 /\
  a<>b /\ a<>c /\ a<>d /\ b<>c /\ b<>d /\ c<>d.
Definition tags a b c d := vec (a*b) (a*c) (a*d) (b*c) (b*d) (c*d) 0.

Theorem needed a b c d (bal:a+b=c+d) (h:apart (tags a b c d)) : good a b c d.
Proof.
  assert (test:forall i j,i<>j -> tags a b c d i <> tags a b c d j)
    by (intros i j ne e;apply ne;exact (h _ _ e)).
  pose proof (test ab p ltac:(discriminate)).
  pose proof (test cd p ltac:(discriminate)).
  pose proof (test ac bd ltac:(discriminate)).
  pose proof (test ac bc ltac:(discriminate)).
  pose proof (test ad cd ltac:(discriminate)).
  pose proof (test ac cd ltac:(discriminate)).
  pose proof (test ab ac ltac:(discriminate)).
  pose proof (test ab ad ltac:(discriminate)).
  pose proof (test ac ad ltac:(discriminate)).
  unfold tags in *;cbn [vec] in *.
  unfold good;repeat split;intro bad;try (subst;nia).
  assert (a= -b) by lia. assert (c= -d) by lia. subst;nia.
Qed.

Lemma cross a b c d (bal:a+b=c+d) (safe:good a b c d) :
    a*b<>c*d /\ a*c<>b*d /\ a*d<>b*c.
Proof.
  assert (e:b=c+d-a) by lia. subst b. unfold good in safe.
  assert (one:(a-c)*(a-d)=c*d-a*(c+d-a)) by ring.
  assert (two:(a-d)*(c+d)=a*c-(c+d-a)*d) by ring.
  assert (three:(a-c)*(c+d)=a*d-(c+d-a)*c) by ring.
  split;[|split];intro bad.
  - assert (h:(a-c)*(a-d)=0) by lia. apply Z.mul_eq_0 in h;lia.
  - assert (h:(a-d)*(c+d)=0) by lia. apply Z.mul_eq_0 in h;lia.
  - assert (h:(a-c)*(c+d)=0) by lia. apply Z.mul_eq_0 in h;lia.
Qed.

Theorem enough a b c d (bal:a+b=c+d) (safe:good a b c d) : apart (tags a b c d).
Proof.
  destruct (cross _ _ _ _ bal safe) as [r [s t]].
  destruct safe as [a0 [b0 [c0 [d0 [s0 [ab0 [ac0 [ad0 [bc0 [bd0 cd0]]]]]]]]]].
  intros i j eq. destruct i,j;try reflexivity;unfold tags in eq;cbn [vec] in eq;exfalso;
    first [congruence
          |apply Z.mul_eq_0 in eq;destruct eq;contradiction
          |symmetry in eq;apply Z.mul_eq_0 in eq;destruct eq;contradiction
          |apply Z.mul_cancel_l in eq;congruence
          |apply Z.mul_cancel_r in eq;congruence
          |rewrite Z.mul_comm in eq;apply Z.mul_cancel_l in eq;congruence
          |rewrite Z.mul_comm in eq;apply Z.mul_cancel_r in eq;congruence].
Qed.

Theorem rule a b c d (bal:a+b+c+d=0) :
    CutPairs.protects (mark a b c d) <-> good a b (-c) (-d).
Proof.
  assert (e:mark a b c d=tags a b (-c) (-d)).
  { unfold mark,tags. rewrite !Z.mul_opp_r,Z.mul_opp_l,Z.opp_involutive. reflexivity. }
  rewrite e,CutPairs.exactly. split;[apply needed|apply enough];lia.
Qed.

Definition mass a b c d := Z.to_nat (Z.abs a+Z.abs b+Z.abs c+Z.abs d).

Theorem lower a b c d (bal:a+b+c+d=0) (ok:CutPairs.protects (mark a b c d)) :
    (8<=mass a b c d)%nat.
Proof.
  apply (rule a b c d bal) in ok. unfold good in ok. unfold mass.
  pose proof (Z.abs_spec a). pose proof (Z.abs_spec b).
  pose proof (Z.abs_spec c). pose proof (Z.abs_spec d). lia.
Qed.

Theorem new_plan : CutPairs.protects (mark 1 (-2) (-2) 3) /\ mass 1 (-2) (-2) 3=8%nat.
Proof. split;[apply rule;[lia|unfold good;lia]|reflexivity]. Qed.

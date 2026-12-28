From Stdlib Require Import Arith List Permutation Lia.
Require Import Covers16 CutBounds Rates16 Once16 AtMost16 Eight16 Lone16 Winning16.

Definition raised p v (x:nat) := p x+(v+1).
Definition target v := v+16*(v+1).
Definition whole p v xs := wins xs /\ bill p xs=v /\ forall ys,wins ys->v<=bill p ys.
Definition survives xs := length xs=16 /\ exists p,distinct p /\ whole p (bill p xs) xs /\
  forall ys,whole p (bill p xs) ys->Permutation ys xs.

Theorem preserves p v : distinct p -> distinct (raised p v).
Proof. intros [h u]. unfold distinct,raised. split;[intros;lia|intros x y i j e;apply u;lia]. Qed.
Lemma total p v xs : bill (raised p v) xs=bill p xs+length xs*(v+1).
Proof.
  induction xs;cbn [bill length];[reflexivity|]. unfold raised at 1. rewrite IHxs,Nat.mul_succ_l. lia.
Qed.

Theorem transfer p v xs : whole (raised p v) (target v) xs <-> winner p v xs.
Proof.
  unfold whole,winner,target. rewrite total. split.
  - intros [h [e g]]. pose proof (floor _ h) as le.
    assert (a:length xs=16).
    { destruct (Nat.eq_dec (length xs) 16) as [a|a];[assumption|].
      pose proof (Nat.mul_le_mono_r 17 (length xs) (v+1) ltac:(lia)). lia. }
    rewrite a in e. split;[now split|]. split;[lia|].
    intros ys [m n]. specialize (g _ m). rewrite total,n in g. lia.
  - intros [[h l] [e g]]. split;[exact h|]. split;[now rewrite l,e|].
    intros ys hy. pose proof (floor _ hy). rewrite total.
    destruct (Nat.eq_dec (length ys) 16) as [a|a].
    + specialize (g _ (conj hy a)). rewrite a;lia.
    + pose proof (Nat.mul_le_mono_r 17 (length ys) (v+1) ltac:(lia)). lia.
Qed.

Theorem survivor xs : survives xs <-> possible xs.
Proof.
  split.
  - intros [l [p [u [[h [e g]] one]]]]. exists p. split;[exact u|]. split.
    + exact (conj (conj h l) (conj e (fun y m=>g _ (proj1 m)))).
    + intros ys [[a _] [e' _]]. exact (one ys (conj a (conj e' g))).
  - intros [p [u [d one]]]. pose proof (proj2 (proj1 d)) as l.
    split;[assumption|]. exists (raised p (bill p xs)). split;[now apply preserves|].
    rewrite total,l. split;[exact (proj2 (transfer _ _ _) d)|].
    exact (fun ys h=>one ys (proj1 (transfer p _ _) h)).
Qed.

Theorem global_count : exactCount survives 61.
Proof.
  destruct count_lone as [s [t h]]. exists s. split;[|assumption].
  intro xs. rewrite survivor. apply t.
Qed.

Theorem global_eight : offered (whole (raised rate 548) (target 548)) 8.
Proof.
  destruct reached as [s [l [a t]]]. exists s. split;[assumption|]. split;[assumption|].
  intros xs m. exact (proj2 (transfer _ _ _) (t xs m)).
Qed.

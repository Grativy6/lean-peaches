From Stdlib Require Import Arith PeanoNat Lia Bool.
Require Import FoldBack.

Definition flipAt b i := if Nat.eqb i 0 then b else negb b.
Definition parent b i := if flipAt b i then 2 else 1.
Definition left b i := if flipAt b i then 0 else 1.
Definition right b i := if flipAt b i then 3 else 1.
Definition zero (i:nat) := 0.
Definition upward d (T L G:word) := forall i, enters T L i ->
  enters T L (i+2^d) /\ G (i+2^d)=G i.
Definition rising a d :=
  localOK (parent false) (left false) (right false) zero /\
  upward d (parent false) (left false) zero /\
  far a d (parent false) (left false) zero /\
  ~reflects a d (parent false) (left false) (right false) zero.
Definition falling a d :=
  localOK (parent true) (left true) (right true) zero /\
  down d (parent true) (left true) zero /\
  ~reflects a d (parent true) (left true) (right true) zero.

Lemma correct b : localOK (parent b) (left b) (right b) zero.
Proof. intro i. unfold parent,left,right,zero. destruct (flipAt b i);lia. Qed.
Lemma never b a d : ~reflects a d (parent b) (left b) (right b) zero.
Proof.
  intro h. destruct (large a d 0 1) as [j [ge pair]].
  pose proof (proj1 (h _ _ pair)) as eq.
  unfold enters,parent,left,flipAt in eq. destruct j;[lia|].
  destruct b;simpl in eq;tauto || lia.
Qed.

Theorem controls a d : rising a d /\ falling a d.
Proof.
  split.
  - split;[apply correct|]. split.
    + intros i _. unfold enters,parent,left,flipAt,zero.
      pose proof (pos d). destruct (Nat.eqb_spec (i+2^d) 0);[lia|];auto.
    + split;[|apply never]. intros i _ b.
      destruct (large a d i (S b)) as [j [ge pair]].
      exists j. split;[lia|]. split;[assumption|].
      unfold enters,parent,left,flipAt,zero. destruct (Nat.eqb_spec j 0);[lia|auto].
  - split;[apply correct|]. split;[|apply never].
    intros i u. unfold enters,parent,left,flipAt in u.
    pose proof (pos d). destruct (Nat.eqb_spec (i+2^d) 0);[lia|].
    simpl in u. lia.
Qed.

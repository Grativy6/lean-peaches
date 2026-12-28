From Stdlib Require Import Arith PeanoNat Lia Bool List.
Require Import PrefixRead SharedEnds ChangedNames Reach Budget RealStart.
Import ListNotations.

Definition original r := exists g,works 289 17 32 r (head 17) g.
Theorem old_price r : original r <-> 17<=r.
Proof.
  split.
  - intros [g [_ [R [_ H]]]].
    apply (fit 17 r g).
    + intros i I. apply R;lia.
    + intros i j I J E. apply (proj1 (complete_iff _ _ _) H i j ltac:(lia) ltac:(lia));[|easy].
      unfold head. rewrite !Nat.div_small by lia;easy.
  - intro B. exists (tail 17). apply divide;lia.
Qed.

Definition unpack e y b := origin e y+((b+16-origin e y mod 16) mod 16).
Definition right e x := unpack e (assign e x) (x mod 16)=x.
Definition middle_pair e := assign e 144=8 /\ assign e 145=8.
Definition test e :=
   ((assign e 144=?8) && (assign e 145=?8) &&
     forallb (fun x=>unpack e (assign e x) (x mod 16)=?x) (seq 0 289))%bool.
Lemma checks : forallb test (seq 2 8)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem exact e : 2<=e<=9 ->
  middle_pair e /\ forall x,x<289 -> right e x.
Proof.
  intro E. pose proof checks as H. rewrite forallb_forall in H.
  specialize (H e ltac:(apply in_seq;lia)). unfold test in H.
  rewrite !andb_true_iff,!Nat.eqb_eq,forallb_forall in H. split;[apply H|].
  intros x X. unfold right. apply Nat.eqb_eq, H, in_seq;lia.
Qed.
Theorem explicit e : 2<=e<=9 ->
  physical (17+e) 16 (assign e) (tail 16) /\
  cost 17 17 (assign e)=target (17+e).
Proof.
  intro E. rewrite translate. apply design;easy.
Qed.
Theorem cheap s : possible 289 17 s 16 <-> 19<=s.
Proof. rewrite together by lia;lia. Qed.

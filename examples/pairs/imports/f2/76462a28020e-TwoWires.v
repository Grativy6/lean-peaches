(* A single yes/no clue supplied to the sender before the depth is coded. *)
From Stdlib Require Import List Arith Bool Lia PeanoNat.
Require Import SignalTable ExchangeRule Hint Lost Repeater ShortClock.
Import ListNotations.
Definition raw i k := (k/2^i mod 2 =? 1).
Definition Logic := bool->bool->bool.
Definition pick (g:Logic) (i j:nat) : Hint := fun k=>g (raw i k) (raw j k).
Definition guide := pick xorb 2 5.
Definition same h := forall k,seven k -> whereAt h k=guide k.
Definition unique (g:Logic) := forall a b,g a b=xorb (xorb a b) (g false false).

Theorem common h : input h /\ economical h <-> same h.
Proof.
  unfold same. split.
  - intros [I [[[A [B C]] R] Q]].
    assert (U : h 11=h 46) by (destruct (h 11),(h 14),(h 46);easy).
    assert (V : h 11=h 91) by (destruct (h 11),(h 14),(h 91);easy).
    destruct I as [I|[_ J]];[easy|].
    assert (M : h 11=h 27) by (destruct (h 11),(h 27),(h 29);easy).
    assert (L : h 11<>h 123) by congruence.
    clear B C R Q. unfold seven,keys. cbn [In].
    intros k [<-|[<-|[<-|[<-|[<-|[<-|[<-|F]]]]]]];try contradiction;
      unfold whereAt;rewrite <-?U,<-?V,<-?M;
      destruct (h 11),(h 14),(h 29),(h 123);vm_compute;easy.
  - intro T.
    pose proof (T 14 ltac:(do 1 right;left;reflexivity)) as H14.
    change (xorb (h 14) (h 11)=true) in H14.
    pose proof (T 27 ltac:(do 2 right;left;reflexivity)) as H27.
    change (xorb (h 27) (h 11)=false) in H27.
    pose proof (T 29 ltac:(do 3 right;left;reflexivity)) as H29.
    change (xorb (h 29) (h 11)=true) in H29.
    pose proof (T 46 ltac:(do 4 right;left;reflexivity)) as H46.
    change (xorb (h 46) (h 11)=false) in H46.
    pose proof (T 91 ltac:(do 5 right;left;reflexivity)) as H91.
    change (xorb (h 91) (h 11)=false) in H91.
    pose proof (T 123 ltac:(do 6 right;left;reflexivity)) as H123.
    change (xorb (h 123) (h 11)=true) in H123.
    unfold input,economical,repeatable,plain.
    clear T. destruct (h 11),(h 14),(h 27),(h 29),(h 46),(h 91),(h 123);
      cbn in *;try discriminate; (split;[right;split|repeat split];discriminate).
Qed.

Theorem both_uses h : may known h 2 /\ cycling h 3 <-> same h.
Proof.
  rewrite one_bit,period_price,<-common. intuition lia.
Qed.
Lemma exact_hint : same guide.
Proof.
  intros k _. unfold whereAt. change (xorb (guide k) false=guide k).
  destruct (guide k);easy.
Qed.

Definition apart i j k l := negb (Bool.eqb (raw i k) (raw i l) && Bool.eqb (raw j k) (raw j l)).
Definition screen i j := apart i j 11 14 && apart i j 27 29 && apart i j 91 123.
Lemma separates g i j k l : pick g i j k<>pick g i j l -> apart i j k l=true.
Proof.
  unfold pick,apart. intro F. rewrite negb_true_iff.
  rewrite <-Bool.not_true_iff_false. intro H. rewrite andb_true_iff,!Bool.eqb_true_iff in H.
  destruct H;congruence.
Qed.
Lemma trim i k : k<128 -> raw i k=raw (Nat.min i 7) k.
Proof.
  intro H. destruct (le_dec i 7);[rewrite Nat.min_l;easy|].
  rewrite Nat.min_r by lia. unfold raw.
  pose proof (Nat.pow_le_mono_r 2 7 i ltac:(lia) ltac:(lia)) as L.
  change (128<=2^i) in L.
  rewrite (Nat.div_small k (2^i) ltac:(lia)),(Nat.div_small k (2^7) ltac:(change (k<128);lia));easy.
Qed.
Lemma positions g i j : i<=j -> plain (pick g i j) -> i=2 /\ j=5.
Proof.
  intros L [A [B C]].
  assert (G : screen i j=true).
  { unfold screen. rewrite (separates _ _ _ _ _ A),(separates _ _ _ _ _ B),
                      (separates _ _ _ _ _ C);easy. }
  assert (S : screen (Nat.min i 7) (Nat.min j 7)=true).
  { unfold screen,apart in G. rewrite !(trim i),!(trim j) in G by lia. exact G. }
  assert (V : forallb (fun a=>forallb (fun b=>negb (screen a b && (a<=?b)) ||
                      ((a=?2) && (b=?5))) (seq 0 8)) (seq 0 8)=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in V. specialize (V (Nat.min i 7) ltac:(apply in_seq;lia)).
  rewrite forallb_forall in V. specialize (V (Nat.min j 7) ltac:(apply in_seq;lia)).
  rewrite S in V. rewrite orb_true_iff,negb_true_iff,andb_true_iff,!Nat.eqb_eq in V.
  cbn [andb] in V. rewrite Nat.leb_gt in V. lia.
Qed.

Theorem raw_known i : may known (raw i) 2 <-> i=0 \/ i=2 \/ i=5.
Proof.
  rewrite one_bit. unfold input.
  destruct (le_dec 7 i).
  - rewrite !(trim i) by lia. rewrite Nat.min_r by lia.
    change ((false<>false \/ (false<>false /\ false<>false)) <-> i=0 \/ i=2 \/ i=5).
    intuition lia.
  - do 7 (destruct i as [|i];[vm_compute;intuition discriminate|]);lia.
Qed.
Theorem raw_hidden i m : ~may hidden (raw i) m.
Proof.
  intro H. pose proof (proj1 (needed _ _ H)) as P.
  pose proof (positions (fun x y=>x) i i (Nat.le_refl i) P). lia.
Qed.

Lemma logic g : repeatable (pick g 2 5) -> unique g.
Proof.
  intros [[A [_ C]] D].
  change (g false false<>g true false) in A.
  change (g false false<>g false true) in C.
  change (g true false<>g true true) in D.
  intros [|] [|];cbn;
    destruct (g false false),(g true false),(g false true),(g true true);easy.
Qed.
Lemma true_hint g : unique g -> same (pick g 2 5).
Proof.
  intros G k _. unfold whereAt,pick,guide. unfold pick.
  change (xorb (g (raw 2 k) (raw 5 k)) (g false false)=xorb (raw 2 k) (raw 5 k)).
  rewrite (G (raw 2 k) (raw 5 k)).
  destruct (raw 2 k),(raw 5 k),(g false false);easy.
Qed.
Theorem pair_rule g i j : i<=j ->
 ((exists m,cycling (pick g i j) m) <-> i=2 /\ j=5 /\ unique g).
Proof.
  intro I. split.
  - intros [m T]. apply period_price in T.
    assert (A : repeatable (pick g i j)) by (unfold economical in T;tauto).
    destruct (positions _ _ _ I (proj1 A)) as [-> ->];auto using logic.
  - intros [-> [-> U]]. exists 3.
    exact (proj2 (proj2 (both_uses _) (true_hint _ U))).
Qed.

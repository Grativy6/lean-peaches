(* Test the original, nonadaptive lamps as one list. *)
From Stdlib Require Import List Arith Lia Bool PeanoNat.
Require Import VoteOverlap Paths Middle LampDesk AllLit.
Import ListNotations.

Definition match_row n (f:nat->mask) i (w:World) :=
  (forall j,w j -> j<n) /\
  (forall k,on (f i) k <-> exists j,w j /\ on (f j) k).
Definition fixed n m :=
  exists f:nat->mask,(forall i,i<n -> length (f i)=m) /\
    forall i,i<n -> forall w,match_row n f i w -> one w.

Lemma empty n : fixed n 0 <-> n=0.
Proof.
  split.
  - intros [f [W C]]. destruct (Nat.eq_dec n 0);[easy|].
    assert (E : f 0=[]) by (apply length_zero_iff_nil;apply W;lia).
    assert (A : match_row n f 0 (fun _=>False)).
    { split;[easy|]. rewrite E. intros [|k];unfold on;cbn;firstorder discriminate. }
    destruct (C 0 ltac:(lia) _ A) as [x [H _]];contradiction.
  - intros ->. exists (fun _=>[]). split;intros;lia.
Qed.
Lemma reveal (x:mask) : length x<>0 -> x=hd false x::tl x.
Proof. destruct x;cbn;easy. Qed.

Lemma join n p (H:forall x,pick p x<1) i w :
    match_row n (fun j=>ask p 0 j::first p j) i w <-> agrees n p i w.
Proof.
  assert (E : pick p (first p i)=0) by (specialize (H (first p i));lia).
  unfold match_row,agrees,reply. rewrite E.
  split.
  - intros [F G];exact (conj F (conj (fun k=>G (S k)) (G 0))).
  - intros [F [G A]]. split;[easy|]. intros [|k];[exact A|exact (G k)].
Qed.

Lemma from_menu n d : fixed n (S d) <-> allows n d 1.
Proof.
  split.
  - intros [f [L C]]. set (p:= Make (fun i=>tl (f i)) (fun _=>0) (fun _ i=>hd false (f i))).
    assert (A : forall x,pick p x<1) by (cbn;lia).
    exists p. split;[intro i;intro I;cbn [p first];rewrite length_tl,L by easy;lia|].
    split;[easy|]. intros i I. split;[exists (fun j=>j=i);apply solo;easy|].
    intros w W. apply (C i I). apply (join n p A i w) in W.
    destruct W as [F G]. split;[easy|]. intro k.
    cbn [p first ask] in G. specialize (G k).
    rewrite <- (reveal (f i) ltac:(rewrite L by easy;lia)) in G.
    split.
    + intro H. destruct (proj1 G H) as [j [J U]]. exists j. split;[easy|].
      rewrite <- (reveal (f j) ltac:(rewrite L by auto;lia)) in U;easy.
    + intros [j [J U]]. apply G. exists j. split;[easy|].
      rewrite <- (reveal (f j) ltac:(rewrite L by auto;lia));easy.
  - intros [p [L [B C]]]. exists (fun j=>ask p 0 j::first p j).
    split;[intros i I;cbn;rewrite L;easy|]. intros i I w H.
    apply (proj2 (C i I)). apply (join n p B);easy.
Qed.
Definition peak m := if m=?0 then 0 else binom m (m/2).
Theorem fixed_iff n m : fixed n m <-> n<=peak m.
Proof.
  destruct m.
  - rewrite empty. cbn;lia.
  - rewrite from_menu,capacity,fixed_price by lia. easy.
Qed.

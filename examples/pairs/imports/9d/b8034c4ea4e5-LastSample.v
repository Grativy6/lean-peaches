From Stdlib Require Import Arith PeanoNat Lia Classical_Prop.
Require Import OneCurve.

Definition finite (live:nat->Prop) := exists T, forall m, T<=m -> ~live m.

Lemma spaced_sequence (live:nat->Prop) gap
    (often:forall start, exists m, start<=m /\ live m) n :
    exists w, spaced n gap w /\ forall i, i<=n -> live (w i).
Proof.
  induction n.
  - destruct (often 0) as [x [_ hit]]. exists (fun _=>x). split;[unfold spaced;intros;lia|auto].
  - destruct IHn as [w [step all]].
    destruct (often (2*w n+gap+1)) as [z [later hit]].
    exists (fun i=>if Nat.eq_dec i (S n) then z else w i). split.
    + intros i j lt le. destruct (Nat.eq_dec i (S n));[lia|].
      destruct (Nat.eq_dec j (S n));[|apply step;lia].
      destruct (Nat.eq_dec i n);[subst;lia|].
      pose proof (step i n ltac:(lia) ltac:(lia));lia.
    + intros i lt. destruct (Nat.eq_dec i (S n));[exact hit|apply all;lia].
Qed.

(* The finitary obstruction above is constructive. The passage from
   lack of unbounded witnesses to a last threshold uses classical logic. *)
Lemma bounded n gap live (env:onCurve n gap live) : finite live.
Proof.
  apply NNPP;intro unbounded.
  assert (often:forall start, exists m, start<=m /\ live m).
  { intro start. apply NNPP;intro never. apply unbounded. exists start.
    intros m late yes. apply never. exists m;auto. }
  destruct (spaced_sequence live gap often n) as [w [step all]].
  exact (spaced_out _ _ _ _ env step all).
Qed.

Definition Sources (sample:nat->nat->nat->Prop) :=
   forall b i, b<=1 -> 4<=i ->
     exists L T (event:nat->nat->Prop),
       (forall c, c<=L -> exists n gap, onCurve n gap (event c)) /\
       (forall m, T<=m -> sample b i m -> exists c, c<=L /\ event c m).

Theorem fixed sample (model:Sources sample) b i (side:b<=1) (index:4<=i) :
    finite (sample b i).
Proof.
  destruct (model b i side index) as [L [T [event [curves assign]]]].
  assert (each:forall c, c<=L -> exists B, forall m, B<=m -> ~event c m).
  { intros c small. destruct (curves c small) as [n [gap ready]].
    exact (bounded n gap (event c) ready). }
  destruct (one_limit (fun c m=> ~event c m) L each) as [U stop].
  exists (Nat.max T U). intros m late hit.
  destruct (assign m ltac:(lia) hit) as [c [valid tagged]].
  exact (stop m ltac:(lia) c valid tagged).
Qed.

Theorem escapes sample (model:Sources sample) I :
    exists T, forall m, T<=m -> forall b, b<=1 -> forall i,
       4<=i -> sample b i m -> I<i.
Proof.
  pose (out:=fun b i m=>4<=i -> sample b i m -> I<i).
  assert (each:forall b, b<=1 -> exists T, forall m, T<=m -> forall i, i<=I -> out b i m).
  { intros b small. apply (one_limit (out b) I).
    intros i _. destruct (le_dec 4 i) as [low|tiny].
    - destruct (fixed _ model b i small low) as [T no]. exists T.
      intros m large _ yes. exfalso. exact (no m large yes).
    - exists 0. unfold out. intros;lia. }
  destruct (one_limit (fun b m=>forall i, i<=I -> out b i m) 1 each) as [T all].
  exists T. intros m high b low i ok hit.
  destruct (le_dec i I); [exact (all m high b low i l ok hit)|lia].
Qed.

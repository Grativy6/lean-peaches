From Stdlib Require Import Arith ZArith Lia.
Require Import PolynomialRows SplitRows Segment MixedTail ThreeCorners ScaledRows WordScale
   ForkModel Minima ForkTail FixedCosts SlopeBudget.
Open Scope Z_scope.

(* The short polynomial can also be longer than k. Each extra
   factor is then constant after normalization, so remove it. *)
Lemma remove_line x d f m v : (height x d<d)%nat ->
    tier v m (line x d f) -> degree f m.
Proof.
  intro H. set (h:=height x d) in *.
  destruct (height_cases x d) as [[L [u U]]|[L _]];[|lia].
  fold h in U. intros [F [N G]].
  assert (P:(h<=v)%nat).
  { destruct (le_dec h v);[easy|]. exfalso. apply N.
    pose proof (product_low x d 0 f (fun i=>Z.divide_1_l _) m) as R.
    eapply lower;[|exact R]. fold h. lia. }
  exists (v-h)%nat.
  assert (low:above (v-h) f).
  { intro j. induction j as [|j IH].
    - apply (discard _ u). rewrite Z.add_comm.
      pose proof (F O) as K. unfold line in K. cbn [prev] in K.
      rewrite Z.mul_0_r,Z.add_0_r,U,<-Z.mul_assoc in K.
      replace v with (h+(v-h))%nat in K by lia.
      rewrite concat,Z.mul_divide_cancel_l in K by apply nonzero. exact K.
    - pose proof (F (S j)) as K. unfold line in K. cbn [prev] in K.
      assert (Q:(bits v|bits d*f j)).
      { apply (lower _ (d+(v-h))%nat);[lia|]. rewrite concat. apply Z.mul_divide_mono_l,IH. }
      pose proof (Z.divide_sub_r _ _ _ K Q) as D.
      rewrite Z.add_simpl_r,U,<-Z.mul_assoc in D.
      replace v with (h+(v-h))%nat in D by lia.
      rewrite concat,Z.mul_divide_cancel_l in D by apply nonzero.
      apply (discard _ u). now rewrite (Z.add_comm (2*u)). }
  assert (P0:forall j, (bits (S v)|bits d*prev f j)).
  { intro j. apply (lower _ (d+(v-h))%nat);[lia|].
    rewrite concat. apply Z.mul_divide_mono_l.
    destruct j;[apply Z.divide_0_r|apply low]. }
  split;[exact low|]. split.
  - intro E. apply N. unfold line. apply Z.divide_add_r;[|apply P0].
    apply (lower _ (h+S (v-h))%nat);[lia|]. rewrite concat.
    apply times_dvd;[apply low_cost|exact E].
  - intros j J. pose proof (Z.divide_sub_r _ _ _ (G j J) (P0 j)) as D.
    unfold line in D. rewrite Z.add_simpl_r,U,<-Z.mul_assoc in D.
    replace (S v) with (h+S (v-h))%nat in D by lia.
    rewrite concat,Z.mul_divide_cancel_l in D by apply nonzero.
    apply (discard _ u). now rewrite (Z.add_comm (2*u)).
Qed.

Lemma peel k n y s m : (k<=n<=137)%nat ->
   degree (piece (Z.of_nat k) (here y) (depthAt s) n) m ->
   degree (full k (here y) (depthAt s)) m.
Proof.
  intros [L N]. induction L as [|j L I];[easy|].
  intros [v V]. apply I;[lia|].
  apply (remove_line (here y-Z.of_nat (S j)) (depthAt s) _ _ v).
  - assert (Z0:(cost (S j)<8)%nat) by (apply eight;lia).
    rewrite (known _ _ (cost (S j)));[unfold depthAt;lia|unfold depthAt;lia|apply exact_cost;lia].
  - apply (transport _ _ _ _ V). intro t.
    cbn [piece]. rewrite W_ok. unfold plus,weight. rewrite FlatRoster.out by lia.
    replace (Z.of_nat 0) with 0 by reflexivity. rewrite !Z.mul_0_r,Z.mul_0_l,Z.add_0_r,Z.sub_diag.
    apply Z.divide_0_r.
Qed.

Definition region y s := 0<=y<bits s.
Lemma area y s : region y s -> 0<=here y<bits (depthAt s).
Proof.
  unfold region,here,depthAt. rewrite concat. change (bits 8) with 256. lia.
Qed.
Theorem read k y s m v : region y s -> (s<=41)%nat -> (v<=orderAt s)%nat ->
    tier v m (local k y s) -> index k (here y) (depthAt s) m.
Proof.
  intros Y L H T. unfold index.
  pose proof (area y s Y) as A. unfold region in Y.
  destruct (le_dec 137 k) as [E|E].
  - assert (D:Z.of_nat 137<here y) by (unfold here;lia).
    apply (propagate _ _ _ 137 v _ A D E).
    + rewrite fee_at by lia. rewrite (proj1 facts). unfold depthAt,orderAt in *. lia.
    + exact T.
  - rewrite empty;[apply (peel _ 137);[lia|exists v;exact T]|easy|unfold here;lia].
Qed.

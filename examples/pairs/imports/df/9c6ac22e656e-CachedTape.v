(* Use one row of low-bit weights for a complete tree. Unlike the
   factorial-scaled version, this form need only retain the desired bits. *)
From Stdlib Require Import Arith ZArith List Lia Ring Bool.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               RawPrefix LowTape MixedTail LastRegion ShortClock SmallWeights ValueColumn.
Import ListNotations.
Open Scope bool_scope.
Open Scope Z_scope.

Lemma change_coeff d p f xs c g : tracks d p f xs -> smooth g ->
    (bits p|c) -> tracks d p (fun t=>f t+c*g t) xs.
Proof.
  intros F G [n N]. destruct xs.
  - destruct F as [L U]. split;[exact L|auto 6 with smooth_db].
  - destruct F as [u [v [U [V E]]]]. exists u,(fun t=>v t+n*g t).
    split;[assumption|]. split;[auto 5 with smooth_db|].
    intro t;rewrite E,N;ring.
Qed.

Fixpoint carry m n a i (ws:list Z) :=
 match i with
 | O=>let u:=1::repeat 0 n in (u,mix m a 1 0 0 u u)
 | S j=>
    let '(f,g):=carry m n a j (tl ws) in
    let l:=a-Z.of_nat i in
    (mix m l 1 (Z.land (hd 0 ws) m) 0 f g, mix m l 1 0 0 g g)
 end.

Lemma carry_ok k d a i p n R ws :
  (p<=R)%nat -> (p<=S n*d)%nat -> SmallWeights.aligned k R i ws ->
  let '(xs,ys):=carry (cap p) n a i ws in
  length xs=length ys /\
  tracks d p (disk (prefix k i) a d) xs /\
  tracks d p (disk (falling (S i)) a d) ys.
Proof.
  intros D E;revert ws;induction i as [|i I];intros ws T.
  - cbn [carry]. pose proof (single d p n 1 E) as Y. split.
    + symmetry;apply mix_len;reflexivity.
    + split;[exact Y|].
      eapply track_same;[exact (mixed d p p a 1 0 0 _ _ _ _ (le_n _) eq_refl Y Y)|].
      intro t;unfold disk;cbn [falling]. change (0+1*(a+bits d*t)*1+0*1=(a+bits d*t-0)*1);ring.
  - destruct ws as [|w ws];[destruct T as [T _];discriminate|].
    destruct (strip_head _ _ _ _ _ T) as [U W].
    specialize (I _ W). cbn [carry tl hd]. destruct (carry _ _ _ _ _) as [xs ys].
    destruct I as [L [F G]].
    assert (M:(bits p|weight k (S i)-Z.land w (cap p))).
    { replace (weight k (S i)-Z.land w (cap p)) with (-(Z.land w (cap p)-weight k (S i))) by ring.
      apply Z.divide_opp_r, mask_left. exact (lower _ _ _ D U). }
    split;[rewrite !mix_len by easy;assumption|];split.
    + pose proof (mixed d p p (a-Z.of_nat (S i)) 1 (Z.land w (cap p)) 0 _ _ _ _ (le_n _) L F G) as H.
      eapply track_same;[exact (change_coeff _ _ _ _ _ (disk (falling (S i)) a d)
                    H (smooth_disk _ _ _ (smooth_fall _)) M)|].
      intro t;unfold disk;cbn [prefix];ring.
    + eapply track_same;[exact (mixed d p p _ 1 0 0 _ _ _ _ (le_n _) eq_refl G G)|].
      intro t;unfold disk;cbn [falling];ring.
Qed.

Definition low_prefix n R ws a d m r (b:bool) :=
 let t:=(r/d)%nat in
 let xs:=fst (carry (cap (S r)) t a m (skipn (n-m) ws)) in
 (m<=?n)%nat && (S r<=?R)%nat && (S r<=?S t*d)%nat &&
 if b then (d<=?r)%nat && lead d r true xs else first_only d (S r) (bits r) xs.

Lemma prefix_ok k n R ws a d m r b :
   SmallWeights.aligned k R n ws ->
   low_prefix n R ws a d m r b=true ->
   slope r b (disk (prefix k m) a d).
Proof.
  intro T;unfold low_prefix;set (t:=(r/d)%nat).
  rewrite !andb_true_iff,!Nat.leb_le. intros [[[M P] Q] J].
  pose proof (carry_ok k d a m (S r) t R _ P Q (restrict _ _ _ _ _ T M)) as Y.
  destruct (carry _ _ _ _ _) as [xs ys];cbn [fst] in J.
  destruct Y as [_ [X _]]. destruct b.
  - rewrite andb_true_iff,Nat.leb_le in J;apply (leading_slope _ _ _ _ _ (proj1 J) X (proj2 J)).
  - apply stationary. exact (first_read _ _ _ _ _ X J).
Qed.

Definition shape n R ws a d c m b :=
 let r:=(fee a d (S m)+m-d)%nat in
 let new:=later m a c in
 (m<=?c)%nat && (r+d=?fee a d (S m)+m)%nat &&
 (negb new || b) && low_prefix n R ws a d m r (b && negb new).

Lemma shape_ok k n R ws a d c m b :
   SmallWeights.aligned k R n ws -> 0<=a<bits d -> Z.of_nat c<a+bits d ->
   shape n R ws a d c m b=true -> atPrefix k a d c m b.
Proof.
  intros T A C;unfold shape. rewrite !andb_true_iff,Nat.leb_le,Nat.eqb_eq.
  set (r:=(_+m-d)%nat). intros [[[M E] L] F].
  assert (Z0:atPrefix k a d m m (b && negb (later m a c))).
  { exists r;split;[exact E|exact (prefix_ok _ _ _ _ _ _ _ _ _ T F)]. }
  pose proof (grow_to k a d m (b && negb (later m a c)) c A C M Z0) as U.
  destruct b,(later m a c);cbn in L,U;try discriminate;apply U;easy.
Qed.

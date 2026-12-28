(* In a local coordinate, each factor supplies its own order and
   every extra coefficient pays for the remaining width of the step. *)
From Stdlib Require Import Arith ZArith Lia Ring.
Require Import PolynomialRows SplitRows Segment ScaledRows ForkModel
    ScanWidth FixedCosts.
Open Scope Z_scope.

Definition scale v r (f:coeffs) :=
   forall j,(bits (v+j*r)|f j).
Lemma linear v r f x d h : (bits h|x) -> (h+r<=d)%nat ->
  scale v r f -> scale (h+v) r (line x d f).
Proof.
  intros X L F j. unfold line. rewrite <-Nat.add_assoc,concat. apply Z.divide_add_r.
  - apply times_dvd;auto.
  - destruct j;[cbn [prev];rewrite Z.mul_0_r;apply Z.divide_0_r|].
    rewrite <-concat.
    replace (h+(v+S j*r))%nat with (h+r+(v+j*r))%nat by nia.
    rewrite concat. apply times_dvd;[apply raise_bits;lia|apply F].
Qed.
Lemma factor h i y : (i<138)%nat -> (h<=cost i)%nat ->
    (bits h|here y-Z.of_nat i).
Proof. intros I L. apply (lower _ _ _ L). destruct (exact_cost i y I) as [z Z0]. rewrite Z0;apply Z.divide_factor_l. Qed.
Lemma bases y s n : (n<=138)%nat ->
   scale (total n) (s+1) (base (here y) (depthAt s) n) /\
   scale (bill n) (s+3) (base (here y) (depthAt s) n).
Proof.
  induction n;intro N.
  - split;intros [|j];[apply Z.divide_1_l|apply Z.divide_0_r|apply Z.divide_1_l|apply Z.divide_0_r].
  - destruct (IHn ltac:(lia)) as [U V].
    assert (C:(cost n<8)%nat) by (apply eight;lia).
    split.
    + change (total (S n)) with (cost n+total n)%nat.
      apply linear;[apply factor;lia|unfold depthAt;lia|exact U].
    + change (bill (S n)) with (clip n+bill n)%nat.
      apply linear;[apply factor;unfold clip;lia|unfold depthAt,clip;lia|exact V].
Qed.

Lemma piece_depth b y s n : (n<138)%nat ->
  scale (bill (S n)-1) (s+3) (piece b (here y) (depthAt s) n).
Proof.
  induction n;intro N.
  - intros [|j];[apply Z.divide_1_l|apply Z.divide_0_r].
  - pose proof (IHn ltac:(lia)) as P.
    assert (Q:(1<=bill (S n))%nat).
    { clear. induction n;[now compute|]. change (1<=clip (S n)+bill (S n))%nat. lia. }
    pose proof (proj1 (small (S n) ltac:(lia))) as V.
    pose proof (linear _ (s+3) _ _ (depthAt s) _
      (factor (clip (S n)) (S n) y N ltac:(unfold clip;lia))
      ltac:(unfold depthAt,clip;lia) P) as X.
    intros j. change (bill (S (S n))) with (clip (S n)+bill (S n))%nat.
    cbn [piece]. unfold plus. apply Z.divide_add_r.
    + replace (clip (S n)+bill (S n)-1)%nat with
        (clip (S n)+(bill (S n)-1))%nat by lia. exact (X j).
    + pose proof (proj2 (bases y s (S n) ltac:(lia))) as Y.
      apply (lower _ (S n+(bill (S n)+j*(s+3)))%nat);[lia|]. rewrite concat.
      apply times_dvd;[unfold W;apply Z.divide_mul_l,Z.divide_factor_r|exact (Y j)].
Qed.

Definition local k y s := piece (Z.of_nat k) (here y) (depthAt s) 137.
Lemma higher k y s i : (3<=i)%nat ->
   (bits (orderAt s+s)|local k y s i).
Proof.
  intro I. pose proof (piece_depth (Z.of_nat k) y s 137 ltac:(lia) i) as H.
  rewrite (proj1 (proj2 facts)) in H. eapply lower;[|exact H]. unfold orderAt. nia.
Qed.

Lemma alters k b y s n e : (n<138)%nat -> (7<=e)%nat -> ending k b e ->
    scale (total (S n)+(e-2)) (s+1)
      (fun j=>piece (Z.of_nat k) (here y) (depthAt s) n j -
              piece (Z.of_nat b) (here y) (depthAt s) n j).
Proof.
  intros N E H. induction n.
  - intro j. cbn [piece]. rewrite Z.sub_diag. apply Z.divide_0_r.
  - pose proof (IHn ltac:(lia)) as P.
    destruct (small (S n) ltac:(lia)) as [_ [D [C _]]].
    set (x:=here y-Z.of_nat (S n)).
    set (f:=fun i=>piece (Z.of_nat k) (here y) (depthAt s) n i-
                   piece (Z.of_nat b) (here y) (depthAt s) n i).
    pose proof (linear _ (s+1) _ x (depthAt s) _
      (factor (cost (S n)) (S n) y N (le_n _))
      ltac:(unfold depthAt;pose proof (proj1 (eight _ N));lia) P) as L.
    intro j.
    assert (U:(bits (S n+(e-Nat.log2 (S n))) | W (Z.of_nat k) (S n)-W (Z.of_nat b) (S n))).
    { rewrite !W_ok,concat. unfold weight. rewrite <-Z.mul_sub_distr_l.
      apply times_dvd;[apply Z.divide_factor_r|apply binary_cost;auto;lia]. }
    change (total (S (S n))) with (cost (S n)+total (S n))%nat.
    rewrite <- (Nat.add_assoc (cost (S n)) (total (S n)) (e-2)). cbn [piece].
    fold x.
    replace (plus (line x (depthAt s) (piece (Z.of_nat k) (here y) (depthAt s) n))
              (W (Z.of_nat k) (S n)) (base (here y) (depthAt s) (S n)) j-
             plus (line x (depthAt s) (piece (Z.of_nat b) (here y) (depthAt s) n))
              (W (Z.of_nat b) (S n)) (base (here y) (depthAt s) (S n)) j)
       with (line x (depthAt s) f j+
             (W (Z.of_nat k) (S n)-W (Z.of_nat b) (S n))*base (here y) (depthAt s) (S n) j)
       by (unfold line,plus,f;destruct j;cbn [prev];ring).
    apply Z.divide_add_r;[exact (L j)|].
    apply (lower _ (S n+(e-Nat.log2 (S n))+(total (S n)+j*(s+1)))%nat);[lia|].
    rewrite concat. apply times_dvd;[exact U|apply (proj1 (bases y s (S n) ltac:(lia)))].
Qed.

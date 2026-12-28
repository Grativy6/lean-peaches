(* A common-power argument permits two different stopping times. A test
   of the leading parity can end much earlier than the reserved-word test. *)
From Stdlib Require Import ZArith Arith Lia Ring Bool.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               RawPrefix LowTape MixedTail LastRegion.
Open Scope bool_scope.
Open Scope Z_scope.

Definition atPrefix k a d i m b :=
   exists r,(r+d=fee a d (S i)+m)%nat /\ slope r b (disk (prefix k i) a d).

Lemma close_factor y j d : -bits d<y-j<bits d ->
   slope (height (y-j) d) (y=?j) (fun t=>y+bits d*t-j).
Proof.
  intro B;destruct (Z.eqb_spec y j) as [E|N].
  - subst j. replace (height (y-y) d) with d.
    + split.
      * exists 0;split;[ring|discriminate].
      * intros t h;exists 0;unfold digit;ring.
    + rewrite Z.sub_diag. clear B. induction d;[easy|].
      cbn [height];change (S d=S (height 0 d));now f_equal.
  - destruct (small_height (y-j) d B ltac:(lia)) as [L [u U]].
    split.
    + exists (1+2*u);split;[now rewrite Z.mul_0_r,Z.add_0_r|intro;exists u;easy].
    + intros t h;destruct (scale_gap _ _ L) as [z Z0];exists z;unfold digit;rewrite Z0;ring.
Qed.

Lemma grow_prefix k a d i m b :
   0<=a<bits d -> Z.of_nat (S i)<a+bits d -> (m<=i)%nat ->
   atPrefix k a d i m b -> (b=true -> a<>Z.of_nat (S i)) ->
   atPrefix k a d (S i) m (b || (a=?Z.of_nat (S i))).
Proof.
  intros A C I [r [R F]] N.
  pose proof (close_factor a (Z.of_nat (S i)) d ltac:(lia)) as D.
  pose proof (low_height (a-Z.of_nat (S i)) d) as L.
  set (q:=height _ _) in *.
  exists (r+q)%nat;split.
  - change (r+q+d=q+fee a d (S i)+m)%nat;lia.
  - pose proof (multiply _ _ _ _ _ _ F D (fun T=>proj2 (Z.eqb_neq _ _) (N T))) as U.
    assert (J:deep (S i) (fun _=>weight k (S i))).
    { apply deep_const;unfold weight;exists (phase (S i)*Z.of_nat (FlatRoster.bin k (S i)));ring. }
    pose proof (paid a d a d (S i) (Z.mod_small _ _ A) (le_n _)) as G.
    pose proof (deep_times _ _ _ _ J G) as X.
    apply (deep_down (S i+fee a d (S i)) (S (r+q)) _ ltac:(lia)) in X.
    eapply slope_same;[exact (preserve _ _ _ _ U X)|].
    intros t;unfold disk;cbn [prefix];ring.
Qed.

Lemma grow_to k a d m b c : 0<=a<bits d -> Z.of_nat c<a+bits d ->
    (m<=c)%nat -> atPrefix k a d m m b ->
    (b=true -> later m a c=false) ->
    atPrefix k a d c m (b || later m a c).
Proof.
  intros A C L F X. induction L as [|i L J].
  - unfold later. destruct (Z.ltb_spec (Z.of_nat m) a),(Z.leb_spec a (Z.of_nat m));
      try lia;now rewrite orb_false_r.
  - assert (E:later m a (S i)=(later m a i || (a=?Z.of_nat (S i)))).
    { unfold later. destruct (Z.ltb_spec (Z.of_nat m) a),
        (Z.leb_spec a (Z.of_nat (S i))),(Z.leb_spec a (Z.of_nat i)),
        (Z.eqb_spec a (Z.of_nat (S i)));try reflexivity;lia. }
    rewrite E,orb_assoc;setoid_rewrite E in X.
    apply grow_prefix;[exact A|exact C|exact L| |].
    + apply J;[lia|intro B;apply X,orb_false_iff in B;tauto].
    + rewrite orb_true_iff;intros [T|T].
      * specialize (X T). apply orb_false_iff in X as [_ V]. now apply Z.eqb_neq.
      * unfold later in T. apply andb_true_iff in T as [_ T];apply Z.leb_le in T;lia.
Qed.

(* A statement at one integer needs only values, not slope data. *)
Definition atWord k a d x i p :=
   (bits (fee a d (S i)+p) | bits d*prefix k i x).

Lemma factor_fee x a i d : x mod bits d=a ->
   (bits (height (a-i) d)|x-i).
Proof.
  intro E. replace (x-i) with ((a-i)+(x-a)) by ring.
  apply Z.divide_add_r;[apply low_cost|].
  apply (lower _ d _ (low_height _ _)).
  rewrite <-E,Z.mod_eq by apply nonzero. exists (x/bits d);ring.
Qed.

Lemma word_to k a d x p c : x mod bits d=a ->
   (p<=c)%nat -> atWord k a d x p p -> atWord k a d x c p.
Proof.
  intros A L F;induction L as [|i L J];[assumption|].
  unfold atWord in *. set (j:=Z.of_nat (S i)).
  set (t:=fee a d (S i)) in *.
  change (bits (height (a-j) d + t + p) |
    bits d*((x-j)*prefix k i x + weight k (S i)*falling (S i) x)).
  rewrite Z.mul_add_distr_l;apply Z.divide_add_r.
  - rewrite <-Nat.add_assoc,concat.
    replace (bits d*((x-j)*prefix k i x)) with ((x-j)*(bits d*prefix k i x)) by ring.
    exact (times_dvd _ _ _ _ (factor_fee _ _ _ _ A) J).
  - pose proof (paid a d x d (S i) A (le_n _)) as U.
    specialize (proj1 U) as W. unfold disk in W;rewrite Z.mul_0_r,Z.add_0_r in W.
    apply (lower _ (d+(S i+t))).
    + pose proof (low_height (a-j) d);lia.
    + rewrite !concat;apply times_dvd;[apply Z.divide_refl|].
      apply times_dvd;[unfold weight;exists (phase (S i)*Z.of_nat (FlatRoster.bin k (S i)));ring|exact W].
Qed.

Lemma use_test k a d x p t :
    (t+d=fee a d (S p)+p)%nat ->
    (bits t | prefix k p x) -> atWord k a d x p p.
Proof.
  unfold atWord. intros E V;rewrite <- E,Nat.add_comm,concat.
  apply times_dvd;[apply Z.divide_refl|exact V].
Qed.

Lemma still k a d c v : calm (Z.of_nat k) a d c v=true ->
    slope v false (disk (prefix k c) a d).
Proof.
  unfold calm. set (p:=S (v+rate c)). set (n:=((p-1)/d)%nat).
  rewrite Bool.andb_true_iff,Nat.leb_le. intros [E X].
  pose proof (alignment p n a k d c E) as B.
  destruct (sweep2 _ _ _ _ _) as [xs ys]. destruct B as [_ [U _]].
  eapply (undo _ (rate c) (fact c));[apply smooth_disk,smooth_prefix|apply nz_fac|easy|].
  apply stationary;exact (first_read _ _ _ _ _ U X).
Qed.

Definition quick_branch n a d c m b :=
 let r:=(fee a d (S m)+m-d)%nat in
 let new:=later m a c in
 (m<=?c)%nat &&
 (r+d=?fee a d (S m)+m)%nat &&
 (negb new || b) &&
 (if b && negb new then checkDisk n a d m r true else calm n a d m r).

Lemma branch_ok k a d c m b : 0<=a<bits d -> Z.of_nat c<a+bits d ->
    quick_branch (Z.of_nat k) a d c m b=true -> atPrefix k a d c m b.
Proof.
  intros A C. unfold quick_branch. repeat rewrite andb_true_iff.
  rewrite Nat.leb_le,Nat.eqb_eq. set (r:=(_+m-d)%nat).
  intros [[[M E] L] F].
  assert (Z:atPrefix k a d m m (b && negb (later m a c))).
  { exists r;split;[assumption|]. destruct (b && _);[apply checked_disk,F|apply still,F]. }
  pose proof (grow_to k a d m (b && negb (later m a c)) c A C M Z) as U.
  destruct b,(later m a c);cbn in L,U;try discriminate;apply U;easy.
Qed.

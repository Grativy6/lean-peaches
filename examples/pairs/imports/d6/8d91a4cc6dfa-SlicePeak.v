(* From tight bounds on powers to the two candidate maxima. *)
From Stdlib Require Import Reals Lia Psatz List ZArith Bool.
Require Import SliceBounds SliceDecay.
Import ListNotations.
Open Scope R_scope.

Fixpoint weight (r : R) (xs : list nat) : R :=
  match xs with [] => 0 | j::js => U*r^j + weight r js end.
Definition value r c a b := a*weight r (ends c) + b*weight r (middle c).
Definition heat r c a := value r c a (50-a).

Lemma quantity r (t : tick r) xs :
  IZR (total low xs) <= weight r xs /\ weight r xs <= IZR (total high xs).
Proof.
  induction xs as [|x xs [a b]].
  - split; apply Rle_refl.
  - change (IZR (low x + total low xs) <= U*r^x + weight r xs /\
           U*r^x + weight r xs <= IZR (high x + total high xs)).
    rewrite !plus_IZR. unfold low at 1. unfold high at 1. rewrite !fetch_ok.
    destruct (decay r t x) as [lo hi]. split; apply Rplus_le_compat; assumption.
Qed.

Lemma endpoint_eq w c a b :
  IZR (endpoint w c a b) = IZR a * IZR (total w (ends c)) + IZR b * IZR (total w (middle c)).
Proof. unfold endpoint. rewrite plus_IZR,!mult_IZR. reflexivity. Qed.

Lemma scores r (t : tick r) c a b :
   (0<=a)%Z -> (0<=b)%Z ->
   IZR (endpoint low c a b) <= value r c (IZR a) (IZR b) /\
   value r c (IZR a) (IZR b) <= IZR (endpoint high c a b).
Proof.
  intros pa pb. rewrite !endpoint_eq. unfold value.
  pose proof (IZR_le _ _ pa). pose proof (IZR_le _ _ pb).
  destruct (quantity r t (ends c)) as [xl xh].
  destruct (quantity r t (middle c)) as [yl yh].
  split; apply Rplus_le_compat; apply Rmult_le_compat_l; assumption.
Qed.

Lemma compare_score r (t : tick r) c d a b :
  (0<=a)%Z -> (0<=b)%Z -> below c d a b = true ->
  value r c (IZR a) (IZR b) < value r d (IZR a) (IZR b).
Proof.
  intros pa pb ok. unfold below in ok. apply Z.ltb_lt, IZR_lt in ok.
  eapply Rle_lt_trans; [exact (proj2 (scores r t c a b pa pb))|].
  eapply Rlt_le_trans; [exact ok|exact (proj1 (scores r t d a b pa pb))].
Qed.

Lemma endpoint_read r (t : tick r) c d a b :
  (0<=a)%Z -> (0<=b)%Z -> (a+b=50)%Z -> below c d a b = true ->
  heat r c (IZR a) < heat r d (IZR a).
Proof.
  intros pa pb sum ok. unfold heat.
  replace (50-IZR a) with (IZR b); [exact (compare_score r t c d a b pa pb ok)|].
  apply (f_equal IZR) in sum. rewrite plus_IZR in sum. lra.
Qed.

Lemma linear_less r c d a u v :
  u<v -> u<=a -> a<=v ->
  heat r c u < heat r d u -> heat r c v < heat r d v -> heat r c a < heat r d a.
Proof.
  intros uv l h left right.
  assert (w : 0 < (v-a)*(heat r d u-heat r c u) + (a-u)*(heat r d v-heat r c v)).
  { destruct (Req_dec a v) as [atEnd|interior].
    - subst a. replace (v-v) with 0 by lra. rewrite Rmult_0_l, Rplus_0_l.
      apply Rmult_lt_0_compat; lra.
    - apply Rplus_lt_le_0_compat; [apply Rmult_lt_0_compat|apply Rmult_le_pos]; lra. }
  apply (Rmult_lt_reg_l (v-u)); [lra|].
  unfold heat, value in w |- *. nra.
Qed.

Lemma linear_le r c d a u v :
  u<v -> u<=a -> a<=v ->
  heat r c u <= heat r d u -> heat r c v <= heat r d v -> heat r c a <= heat r d a.
Proof.
  intros uv l h left right.
  assert (w : 0 <= (v-a)*(heat r d u-heat r c u) + (a-u)*(heat r d v-heat r c v)).
  { apply Rplus_le_le_0_compat; apply Rmult_le_pos; lra. }
  apply (Rmult_le_reg_l (v-u)); [lra|].
  unfold heat, value in w |- *. nra.
Qed.

Lemma same_ages x y : equalAges x y=true -> x=y.
Proof.
  revert y. induction x as [|a x ih]; intros [|b y] h; try discriminate; [reflexivity|].
  cbn in h. apply andb_true_iff in h as [first rest].
  rewrite (proj1 (Nat.eqb_eq a b) first), (ih y rest). reflexivity.
Qed.

Lemma same_trace c d : equalTrace c d=true -> c=d.
Proof.
  destruct c,d. unfold equalTrace. intro h. apply andb_true_iff in h as [a b].
  apply same_ages in a,b. cbn in a,b. congruence.
Qed.

Lemma read_cover r (t:tick r) c d a :
    covered c d=true -> 25<=a -> a<=50 -> heat r c a <= heat r d a.
Proof.
  intros ok l h. unfold covered in ok.
  apply andb_true_iff in ok as [p q]. apply orb_true_iff in p,q.
  apply (linear_le r c d a 25 50); try lra.
  - destruct p as [same|less].
    + apply same_trace in same. subst. apply Rle_refl.
    + left. exact (endpoint_read r t _ _ 25 25 ltac:(lia) ltac:(lia) eq_refl less).
  - destruct q as [same|less].
    + apply same_ages in same. unfold heat,value. rewrite same. lra.
    + left. exact (endpoint_read r t _ _ 50 0 ltac:(lia) ltac:(lia) eq_refl less).
Qed.

Definition Lower r a cool hot :=
  exists q, In q hot /\ forall p, In p cool -> heat r p a < heat r q a.
Definition Top r a q xs := In q xs /\ forall p, In p xs -> heat r p a <= heat r q a.
Definition Tied r a :=
  exists u v, Top r a u slow /\ Top r a v fast /\ heat r u a = heat r v a.

Lemma present p bound j i x u :
    (j < bound)%nat -> (i < 5)%nat ->
    x = ((80*Z.of_nat j + 7*Z.of_nat i) mod p)%Z ->
    (u=21%Z \/ u=28%Z) -> In (atPoint p x u) (flat_map (row p) (seq 0 bound)).
Proof.
  intros hj hi eq stop.
  apply in_flat_map. exists j. split; [apply in_seq;lia|].
  unfold row. apply in_flat_map. exists i. split; [apply in_seq;lia|].
  rewrite <-eq. apply in_map. unfold times.
  destruct ((_ && _) && _)%bool; cbn [In]; intuition congruence.
Qed.

Lemma s_mem : In s slow.
Proof. apply (present _ _ 1 0); first [reflexivity|right;reflexivity|lia]. Qed.
Lemma f_mem : In f fast.
Proof. apply (present _ _ 10 0); first [reflexivity|right;reflexivity|lia]. Qed.
Lemma m_mem : In m fast.
Proof. apply (present _ _ 5 3); first [reflexivity|right;reflexivity|lia]. Qed.
Lemma e_mem : In e fast.
Proof. apply (present _ _ 5 3); first [reflexivity|left;reflexivity|lia]. Qed.

Lemma slow_check c : In c slow -> goodSlow c=true.
Proof.
  intro h. exact (proj1 (forallb_forall _ _) (proj1 (proj2 numerical)) c h).
Qed.
Lemma fast_check c : In c fast -> goodFast c=true.
Proof.
  intro h. exact (proj1 (forallb_forall _ _) (proj2 (proj2 numerical)) c h).
Qed.

(* Keep the already checked finite data abstract during interpolation. *)
Local Opaque slow fast s f m e below covered total weight.
Lemma slow_facts c : In c slow ->
  below c e 0 50 = true /\ below c e 8 42 = true /\
  below c m 8 42 = true /\ below c m 9 41 = true /\
  below c f 9 41 = true /\ below c f 25 25 = true /\ covered c s = true.
Proof.
  intro mem. pose proof (slow_check _ mem) as ok. unfold goodSlow in ok.
  apply andb_true_iff in ok as [ok last].
  apply andb_true_iff in ok as [ok sixth].
  apply andb_true_iff in ok as [ok fifth].
  apply andb_true_iff in ok as [ok fourth].
  apply andb_true_iff in ok as [ok third].
  apply andb_true_iff in ok as [ok second].
  exact (conj ok (conj second (conj third (conj fourth (conj fifth (conj sixth last)))))).
Qed.

Lemma lighter r (t:tick r) a : 0<=a -> a<=25 -> Lower r a slow fast.
Proof.
  intros amin amax. destruct (Rle_dec a 8) as [tiny|rest].
  - exists e. split; [exact e_mem|]. intros c mem.
    destruct (slow_facts _ mem) as [a0 [a8 _]].
    apply (linear_less r c e a 0 8); try lra.
    + exact (endpoint_read r t c e 0 50 ltac:(lia) ltac:(lia) eq_refl a0).
    + exact (endpoint_read r t c e 8 42 ltac:(lia) ltac:(lia) eq_refl a8).
  - destruct (Rle_dec a 9) as [medium|heavy].
    + exists m. split; [exact m_mem|]. intros c mem.
      destruct (slow_facts _ mem) as [_ [_ [a8 [a9 _]]]].
      apply (linear_less r c m a 8 9); try lra.
      * exact (endpoint_read r t c m 8 42 ltac:(lia) ltac:(lia) eq_refl a8).
      * exact (endpoint_read r t c m 9 41 ltac:(lia) ltac:(lia) eq_refl a9).
    + exists f. split; [exact f_mem|]. intros c mem.
      destruct (slow_facts _ mem) as [_ [_ [_ [_ [a9 [a25 _]]]]]].
      apply (linear_less r c f a 9 25); try lra.
      * exact (endpoint_read r t c f 9 41 ltac:(lia) ltac:(lia) eq_refl a9).
      * exact (endpoint_read r t c f 25 25 ltac:(lia) ltac:(lia) eq_refl a25).
Qed.

Lemma heavier r (t:tick r) a : 25<=a -> a<=50 ->
  Top r a s slow /\ Top r a f fast.
Proof.
  intros lo hi. split.
  - split; [exact s_mem|]. intros c mem.
    destruct (slow_facts _ mem) as [_ [_ [_ [_ [_ [_ good]]]]]].
    exact (read_cover r t c s a good lo hi).
  - split; [exact f_mem|]. intros c mem.
    exact (read_cover r t c f a (fast_check _ mem) lo hi).
Qed.

Definition offset r := 50*(weight r (middle f)-weight r (middle s)).
Definition swing r :=
  weight r (ends s)-weight r (ends f) + weight r (middle f)-weight r (middle s).
Definition cut r := offset r / swing r.

Lemma gap r a : heat r f a - heat r s a = offset r - a * swing r.
Proof. unfold heat, value, offset, swing. ring. Qed.

Lemma endpoints r (t:tick r) :
  2630476743*swing r < 100000000*offset r /\ 100000000*offset r < 2630476744*swing r.
Proof.
  pose proof (proj1 numerical) as test. unfold bracket in test.
  apply andb_true_iff in test as [l h].
  pose proof (compare_score r t s f 2630476743 2369523257 ltac:(lia) ltac:(lia) l) as lo.
  pose proof (compare_score r t f s 2630476744 2369523256 ltac:(lia) ltac:(lia) h) as hi.
  unfold value in lo,hi. unfold offset,swing. split; lra.
Qed.

Lemma positive r (t:tick r) : 0<swing r.
Proof. destruct (endpoints r t); lra. Qed.

Lemma meets r (t:tick r) : cut r * swing r = offset r.
Proof. pose proof (positive r t). unfold cut. field. lra. Qed.

Lemma cut_bounds r (t:tick r) :
    2630476743 < 100000000 * cut r /\ 100000000 * cut r < 2630476744.
Proof.
  pose proof (positive r t) as pos.
  destruct (endpoints r t) as [lo hi]. rewrite <- (meets r t) in lo,hi.
  split; apply (Rmult_lt_reg_r _ _ _ pos); lra.
Qed.

Lemma inside r (t:tick r) : 26<cut r /\ cut r<27.
Proof. destruct (cut_bounds r t). lra. Qed.

Lemma lower_iff r a x y xs ys :
   Top r a x xs -> Top r a y ys ->
   (Lower r a xs ys <-> heat r x a < heat r y a).
Proof.
  intros [hx topx] [hy topy]. split.
  - intros [z [hz le]]. specialize (le x hx). specialize (topy z hz). lra.
  - intro le. exists y. split; [assumption|]. intros z hz. specialize (topx z hz). lra.
Qed.

Lemma tie_iff r a :
  Top r a s slow -> Top r a f fast ->
  (Tied r a <-> heat r s a = heat r f a).
Proof.
  intros [hs tops] [hf topf]. split.
  - intros [x [y [[hx topx] [[hy topy] same]]]].
    specialize (tops x hx). specialize (topf y hy).
    specialize (topx s hs). specialize (topy f hf). lra.
  - intro same. exists s,f. exact (conj (conj hs tops) (conj (conj hf topf) same)).
Qed.

Lemma opposite r a X Y : Lower r a X Y -> ~Lower r a Y X.
Proof.
  intros [y [hy under]] [x [hx over]].
  exact (Rlt_asym _ _ (under _ hx) (over _ hy)).
Qed.
Lemma untied r a : Lower r a slow fast -> ~Tied r a.
Proof.
  intros [y [hy under]] [u [v [[hu _] [[_ hit] same]]]].
  specialize (under u hu). specialize (hit y hy). lra.
Qed.

Lemma who r (t:tick r) a : 0<=a -> a<=50 ->
    (Lower r a slow fast <-> a<cut r) /\
    (Tied r a <-> a=cut r) /\
    (Lower r a fast slow <-> cut r<a).
Proof.
  intros l h. destruct (Rle_dec a 25) as [light|heavy].
  - pose proof (lighter r t a l light) as win.
    pose proof (opposite _ _ _ _ win) as lose.
    pose proof (untied _ _ win) as different.
    destruct (inside r t) as [lo hi]. split; [split; [lra|intros; assumption]|].
    split; split; intro bad; exfalso; first [exact (lose bad)|exact (different bad)|lra].
  - destruct (heavier r t a ltac:(lra) h) as [ls lf].
    rewrite (lower_iff _ _ _ _ _ _ ls lf), (lower_iff _ _ _ _ _ _ lf ls), (tie_iff _ _ ls lf).
    pose proof (gap r a) as formula. rewrite <- (meets r t) in formula.
    pose proof (positive r t) as pos. split; [|split]; split; intro tested; nra.
Qed.

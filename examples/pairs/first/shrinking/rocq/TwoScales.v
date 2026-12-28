From Stdlib Require Import Reals Psatz RiemannInt MVT.
Open Scope R_scope.

(* Room A. Same swirl, independent definition by improper Riemann integration. *)
Definition Scalar := R.
Definition allR (p : R -> Prop) := forall x, p x.
Definition everyRun (p : R -> R -> R -> R -> Prop) :=
  forall C a v r, 0 < a -> 0 < v -> 0 < r -> p C a v r.
Definition everyScale (p : R -> Prop) := forall x, 0 < x -> p x.
Definition everySeries (p : (nat -> R) -> Prop) := forall s, (forall n, 0 < s n) -> p s.
Definition fades (s : nat -> R) :=
  forall e : R, 0 < e -> exists N, forall n, (N <= n)%nat -> Rabs (s n) < e.
Definition width (a v t : R) := a + 4*v*t.
Definition z (a r : R) := 2*r^2/a.
Definition energy (C a : R) := PI*C^2/(8*a^2).
Definition scale (C r : R) := PI*C^2/(16*r^4).
Definition four (x : R) := (6+6*x+3*x^2+x^3)*exp (-x).
Definition power (C a v r t : R) :=
  let s := width a v t in v*(PI*C^2/s^3)*(z s r)^2*exp (-(z s r)).
Definition measured (C a v r w : R) :=
  forall e : R, 0 < e -> exists T : R, 0 <= T /\
  forall t : R, T <= t -> exists h : Riemann_integrable (power C a v r) 0 t,
    Rabs (RiemannInt h - w) < e.
Definition both (p q : Prop) := p /\ q.
Definition iffP (p q : Prop) := p <-> q.
Definition given (p q : Prop) := p -> q.
Definition eqR (a b : R) := a = b.
Definition leR (a b : R) := a <= b.
Definition ltR (a b : R) := a < b.
Definition mulR (a b : R) := a * b.
Definition divR (a b : R) := a / b.
Definition sq (x : R) := x^2.
Definition lo (x y : R) := Rmin x y.
Definition zero := 0.
Definition one := 1.
Definition two := 2.
Definition three := 3.
Definition packet (x : R) := (6 - four (2*x))/2.
Definition share := 3 - 19*exp (-2).
Definition initial (k : R) := PI*k^2/8.
Definition limitWork (C a r : R) := scale C r * (6 - four (z a r)).

Definition gain : Scalar -> Scalar :=
  fun x => divR (packet x) (sq x)
.

Definition thin : Scalar -> Scalar :=
  fun x => lo (sq x) (divR one (sq x))
.

Definition ceilingAt : Scalar -> Scalar :=
  fun x => lo (mulR two (sq x)) (divR three (sq x))
.

Definition allowance : Scalar -> Scalar -> Scalar -> Scalar :=
  fun E a r => mulR E (divR (mulR three (sq a)) (sq (sq r)))
.

Definition IntegralLaw : Prop :=
  everyRun (fun C a v r => allR (fun w =>
    iffP (measured C a v r w) (eqR w (limitWork C a r))))
.

Definition FixedLaw : Prop :=
  everyRun (fun C a v r => allR (fun w =>
    given (measured C a v r w)
      (both (leR zero w) (leR w (allowance (energy C a) a r)))))
.

Definition RatioLaw : Prop :=
  everyRun (fun C a v r =>
    measured C a v r (mulR (energy C a) (gain (divR (sq r) a))))
.

Definition ScaleLaw : Prop :=
  everyScale (fun x =>
    both (leR (mulR share (thin x)) (gain x))
         (leR (gain x) (ceilingAt x)))
.

Definition TouchLaw : Prop :=
  both (ltR zero share)
    (both (eqR (thin one) one) (eqR (gain one) share))
.

Definition ZoomLaw : Prop :=
  allR (fun k => everyScale (fun r => everyScale (fun v =>
    both (eqR (energy (mulR k (sq r)) (sq r)) (initial k))
         (measured (mulR k (sq r)) (sq r) v r (mulR (initial k) share)))))
.

Definition EscapeLaw : Prop :=
  everySeries (fun s =>
    iffP (fades (fun n => gain (s n))) (fades (fun n => thin (s n))))
.

Definition QuarterLaw : Prop :=
  allR (fun E => everyScale (fun a => everyScale (fun r =>
    eqR (allowance E (divR a two) r) (divR (allowance E a r) (sq two)))))
.

Lemma four_diff (x : R) : derivable_pt_lim four x (-x^3 * exp (-x)).
Proof.
  pose proof (derivable_pt_lim_id x) as I.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const 6 x)
    (derivable_pt_lim_scal _ 6 _ _ I)) as H.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ H
    (derivable_pt_lim_scal _ 3 _ _ (derivable_pt_lim_pow x 2))) as H2.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ H2 (derivable_pt_lim_pow x 3)) as H3.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ (derivable_pt_lim_opp _ _ _ I)
    (derivable_pt_lim_exp (-x))) as D.
  pose proof (derivable_pt_lim_mult _ _ _ _ _ H3 D) as F.
  unfold plus_fct, mult_fct, mult_real_fct, opp_fct, id, fct_cte, comp in F.
  simpl in F.
  match type of F with derivable_pt_lim _ _ ?l =>
    replace (-x^3 * exp (-x)) with l by ring end.
  exact F.
Qed.

Definition accumulated (C a v r t : R) :=
  scale C r * four (z (width a v t) r).

Lemma rate (C a v r t : R) (hr : 0 < r) (hs : 0 < width a v t) :
  derivable_pt_lim (accumulated C a v r) t (power C a v r t).
Proof.
  assert (W : derivable_pt_lim (width a v) t (0+(4*v)*1)).
  { exact (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const a t)
      (derivable_pt_lim_scal _ (4*v) _ _ (derivable_pt_lim_id t))). }
  pose proof (derivable_pt_lim_div _ _ _ _ _ (derivable_pt_lim_const (2*r^2) t)
    W (Rgt_not_eq _ _ hs)) as D.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ D (four_diff _)) as F.
  pose proof (derivable_pt_lim_scal _ (scale C r) _ _ F) as K.
  unfold div_fct, fct_cte, Rsqr, comp, mult_real_fct in K.
  match type of K with derivable_pt_lim _ _ ?l =>
    replace (power C a v r t) with l end.
  - exact K.
  - unfold power, scale, z. field. split; lra.
Qed.

Lemma finite_time (C a v r t : R) (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
  (ht : 0 <= t) :
  exists h : Riemann_integrable (power C a v r) 0 t,
    RiemannInt h = accumulated C a v r t - accumulated C a v r 0.
Proof.
  assert (cont : forall x, 0 <= x <= t -> continuity_pt (power C a v r) x).
  { intros x H. unfold power, width, z. reg; try apply pow_nonzero; nra. }
  assert (A : antiderivative (power C a v r) (accumulated C a v r) 0 t).
  { split; [|exact ht]. intros x H.
    pose proof (rate C a v r x hr ltac:(unfold width; nra)) as d.
    assert (pr : derivable_pt (accumulated C a v r) x) by (eexists; exact d).
    exists pr. symmetry. apply derive_pt_eq_0. exact d. }
  exists (continuity_implies_RiemannInt ht cont).
  rewrite (RiemannInt_P20 ht (FTC_P1 ht cont)).
  destruct (@antiderivative_Ucte _ _ _ _ _ (RiemannInt_P29 ht cont) A) as [b E].
  rewrite (E t), (E 0); [ring|lra|lra].
Qed.

Lemma limit_measured (C a v r : R) (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) :
    measured C a v r (limitWork C a r).
Proof.
  intros e he.
  set (G := fun u => scale C r * (four u - four (z a r))).
  assert (cont : continuity_pt G 0).
  { unfold G, four. reg. }
  destruct (cont e he) as [d [hd near]].
  set (T := (2*r^2/d)/(4*v)).
  assert (hT : 0 < T) by (unfold T; repeat apply Rdiv_lt_0_compat; nra).
  exists T. split; [lra|]. intros t ht.
  destruct (finite_time C a v r t ha hv hr ltac:(lra)) as [h E].
  exists h. rewrite E.
  assert (hs : 0 < width a v t) by (unfold width; nra).
  assert (h0 : 0 < z (width a v t) r) by (apply Rdiv_lt_0_compat; nra).
  assert (h1 : z (width a v t) r < d).
  { apply (Rmult_lt_reg_r (width a v t) _ _ hs).
    unfold z. rewrite <- Rmult_div_swap, Rmult_div_l by lra.
    assert (H : 2*r^2 = d*(4*v*T)) by (unfold T; field; split; lra).
    rewrite H. apply Rmult_lt_compat_l; [exact hd|]. unfold width. nra. }
  specialize (near (z (width a v t) r)).
  change ((True /\ 0 <> z (width a v t) r) /\ Rabs (z (width a v t) r - 0) < d ->
          Rabs (G (z (width a v t) r) - G 0) < e) in near.
  assert (start : width a v 0 = a) by (unfold width; ring).
  assert (endpt : G 0 = limitWork C a r).
  { unfold G, limitWork. assert (four 0=6) by
      (unfold four; rewrite Ropp_0, exp_0; ring). now rewrite H. }
  rewrite endpt in near. unfold accumulated. rewrite start, <- Rmult_minus_distr_l.
  apply near. split; [split; [exact I|lra]|apply Rabs_def1; lra].
Qed.

Lemma single_reading (C a v r x y : R) :
    measured C a v r x -> measured C a v r y -> x=y.
Proof.
  intros X Y.
  assert (small : forall e, 0 < e -> -e < x-y < e).
  { intros e he.
    destruct (X (e/2) ltac:(lra)) as [u [hu U]].
    destruct (Y (e/2) ltac:(lra)) as [w [hw W]].
    destruct (U (u+w) ltac:(lra)) as [h1 A].
    destruct (W (u+w) ltac:(lra)) as [h2 B].
    rewrite (RiemannInt_P5 h2 h1) in B.
    apply Rabs_def2 in A. apply Rabs_def2 in B. lra. }
  destruct (total_order_T x y) as [[lt|eq]|gt]; [specialize (small (y-x))| |specialize (small (x-y))]; lra.
Qed.

Theorem integral_law : IntegralLaw.
Proof.
  intros C a v r ha hv hr w. split.
  - intro H. exact (single_reading _ _ _ _ _ _ H (limit_measured C a v r ha hv hr)).
  - intro H. unfold eqR in H. subst w. exact (limit_measured C a v r ha hv hr).
Qed.

Lemma packet_diff (x : R) :
  derivable_pt_lim packet x (8*x^3*exp (-(2*x))).
Proof.
  pose proof (derivable_pt_lim_comp _ _ _ _ _
    (derivable_pt_lim_scal _ 2 _ _ (derivable_pt_lim_id x)) (four_diff _)) as d.
  pose proof (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_const 6 x) d) as h.
  pose proof (derivable_pt_lim_scal _ (/2) _ _ h) as F.
  unfold minus_fct, mult_real_fct, id, fct_cte, comp in F.
  unfold packet, Rdiv.
  eapply derivable_pt_lim_ext with (f:= fun u => /2 * (6-four (2*u))).
  - intro. ring.
  - match type of F with derivable_pt_lim _ _ ?l =>
      replace (8*x^3*exp (-(2*x))) with l by field end.
    exact F.
Qed.

Lemma packet_zero : packet 0 = 0.
Proof.
  unfold packet, four. rewrite Rmult_0_r, Ropp_0, exp_0. field.
Qed.

Lemma packet_up (a b : R) (ha : 0 <= a) (h : a < b) : packet a < packet b.
Proof.
  destruct (MVT_cor2 packet (fun t => 8*t^3*exp (-(2*t))) a b h
    (fun t _ => packet_diff t)) as [c [E H]].
  assert (P : 0 < 8*c^3*exp (-(2*c))*(b-a)).
  { repeat apply Rmult_lt_0_compat; try apply exp_pos; try apply pow_lt; lra. }
  lra.
Qed.

Lemma packet_small (x : R) (hx : 0 < x) : packet x <= 2*x^4.
Proof.
  set (f := fun t => 2*t^4 - packet t).
  set (d := fun t => 8*t^3*(1-exp (-(2*t)))).
  assert (D : forall t, 0 <= t <= x -> derivable_pt_lim f t (d t)).
  { intros t H.
    pose proof (derivable_pt_lim_minus _ _ _ _ _
      (derivable_pt_lim_scal _ 2 _ _ (derivable_pt_lim_pow t 4)) (packet_diff t)) as F.
    simpl in F. unfold d.
    match type of F with derivable_pt_lim _ _ ?l =>
      replace (8*t^3*(1-exp (-(2*t)))) with l by ring end.
    exact F. }
  destruct (MVT_cor2 f d 0 x hx D) as [c [E H]].
  assert (L : exp (-(2*c)) < 1) by
    (rewrite <- exp_0; apply exp_increasing; lra).
  assert (P : 0 < d c * (x-0)).
  { unfold d. repeat apply Rmult_lt_0_compat; try apply pow_lt; lra. }
  unfold f in E. rewrite packet_zero in E. lra.
Qed.

Lemma packet_large (x : R) (hx : 0 < x) : packet x <= 3.
Proof.
  assert (H : 0 < four (2*x)).
  { unfold four. apply Rmult_lt_0_compat; [|apply exp_pos].
    repeat first [apply Rplus_lt_0_compat | apply Rmult_lt_0_compat | apply pow_lt]; lra. }
  unfold packet. lra.
Qed.

Lemma packet_lower (x : R) (hx : 0 < x) (hu : x <= 1) :
  x^4 * packet 1 <= packet x.
Proof.
  set (f := fun t => packet (x*t) - x^4 * packet t).
  set (d := fun t => 8*x^4*t^3*(exp (-(2*(x*t))) - exp (-(2*t)))).
  assert (D : forall t, 0 <= t <= 1 -> derivable_pt_lim f t (d t)).
  { intros t H.
    pose proof (derivable_pt_lim_comp _ _ _ _ _
      (derivable_pt_lim_scal _ x _ _ (derivable_pt_lim_id t)) (packet_diff _)) as K.
    pose proof (derivable_pt_lim_minus _ _ _ _ _ K
      (derivable_pt_lim_scal _ (x^4) _ _ (packet_diff t))) as F.
    unfold mult_real_fct, id in F. unfold d.
    match type of F with derivable_pt_lim _ _ ?l =>
      replace (8*x^4*t^3*(exp (-(2*(x*t))) - exp (-(2*t)))) with l by ring end.
    exact F. }
  destruct (MVT_cor2 f d 0 1 Rlt_0_1 D) as [c [E H]].
  assert (K : exp (-(2*c)) <= exp (-(2*(x*c)))).
  { destruct hu as [lt|eq].
    - left. apply exp_increasing. nra.
    - rewrite eq, Rmult_1_l. right. reflexivity. }
  assert (P : 0 <= d c * (1-0)).
  { unfold d. repeat apply Rmult_le_pos; try apply pow_le; lra. }
  unfold f in E. rewrite Rmult_1_r, Rmult_0_r, packet_zero in E. nra.
Qed.

Lemma packet_one : packet 1 = share.
Proof.
  unfold packet, share, four. rewrite Rmult_1_r. replace (-2) with (-(2)) by ring. field.
Qed.

Lemma share_pos : 0 < share.
Proof.
  pose proof (packet_up 0 1 (Rle_refl 0) Rlt_0_1).
  now rewrite packet_zero, packet_one in H.
Qed.

Theorem scale_law : ScaleLaw.
Proof.
  intros x hx. unfold both, leR, gain, thin, ceilingAt, mulR, divR, sq, lo, one, two, three.
  assert (x2 : 0 < x^2) by (apply pow_lt; assumption).
  assert (drop : forall y, y / x^2 * x^2 = y)
    by (intro y; rewrite <- Rmult_div_swap, Rmult_div_l; lra).
  split.
  - apply (Rmult_le_reg_r (x^2) _ _ x2). rewrite drop.
    destruct (Rle_lt_dec x 1) as [L|G].
    + eapply Rle_trans with (share * x^2 * x^2).
      * apply Rmult_le_compat_r; [lra|].
        apply Rmult_le_compat_l; [left; exact share_pos|apply Rmin_l].
      * rewrite <- packet_one. replace (packet 1 * x^2 * x^2) with (x^4*packet 1) by ring.
        exact (packet_lower x hx L).
    + eapply Rle_trans with (share * (1/x^2) * x^2).
      * apply Rmult_le_compat_r; [lra|].
        apply Rmult_le_compat_l; [left; exact share_pos|apply Rmin_r].
      * rewrite Rmult_assoc, drop, Rmult_1_r, <- packet_one.
        left. exact (packet_up 1 x ltac:(lra) G).
  - apply Rmin_glb.
    + apply (Rmult_le_reg_r (x^2) _ _ x2). rewrite drop.
      replace (2*x^2*x^2) with (2*x^4) by ring. apply packet_small. exact hx.
    + apply (Rmult_le_reg_r (x^2) _ _ x2). rewrite !drop. apply packet_large. exact hx.
Qed.

Theorem touch_law : TouchLaw.
Proof.
  split; [exact share_pos|]. split; unfold eqR, thin, gain, one, sq, divR, lo.
  - replace (1^2) with 1 by ring. rewrite Rdiv_1_r. apply Rmin_left. lra.
  - rewrite packet_one. field.
Qed.

Lemma envelope (x : R) (hx : 0 < x) :
  0 < thin x /\ share * thin x <= gain x /\ gain x <= 3*thin x.
Proof.
  destruct (scale_law x hx) as [L U].
  assert (h : 0 < x^2) by (apply pow_lt; exact hx).
  split.
  - apply Rmin_glb_lt; [exact h|]. apply Rdiv_lt_0_compat; [exact Rlt_0_1|exact h].
  - split; [exact L|].
    unfold thin, lo, sq, one, divR.
    unfold leR, ceilingAt, mulR, divR, two, three, lo, sq in U.
    eapply Rle_trans; [exact U|]. destruct (Rle_dec (x^2) (1/x^2)) as [H|H].
    + rewrite (Rmin_left _ _ H). eapply Rle_trans; [apply Rmin_l|]. lra.
    + rewrite (Rmin_right (x^2) (1/x^2)) by lra.
      eapply Rle_trans; [apply Rmin_r|]. right; field. lra.
Qed.

Theorem ratio_law : RatioLaw.
Proof.
  intros C a v r ha hv hr.
  apply (proj2 (integral_law C a v r ha hv hr _)).
  unfold eqR, limitWork, gain, energy, scale, mulR, divR, sq, packet, z.
  replace (2 * (r^2/a)) with (2*r^2/a) by (field; lra).
  field; split; lra.
Qed.

Theorem fixed_law : FixedLaw.
Proof.
  intros C a v r ha hv hr w hw.
  pose proof (single_reading _ _ _ _ _ _ hw (ratio_law C a v r ha hv hr)) as E.
  subst w. unfold both, allowance, leR, mulR, sq, divR, three, zero.
  assert (hp : 0 < r^2/a) by (apply Rdiv_lt_0_compat; nra).
  assert (en : 0 <= energy C a).
  { unfold energy. unfold Rdiv. apply Rmult_le_pos.
    - apply Rmult_le_pos; [left; apply PI_RGT_0|nra].
    - left; apply Rinv_0_lt_compat. nra. }
  destruct (envelope _ hp) as [H [L U]].
  split.
  - apply Rmult_le_pos; [exact en|]. eapply Rle_trans; [|exact L].
    left. apply Rmult_lt_0_compat; [exact share_pos|exact H].
  - apply Rmult_le_compat_l; [exact en|].
    eapply Rle_trans; [exact U|]. unfold thin, lo, one, sq, divR.
    eapply Rle_trans with (3*(1/(r^2/a)^2)).
    + apply Rmult_le_compat_l; [lra|apply Rmin_r].
    + right. field; split; lra.
Qed.

Theorem zoom_law : ZoomLaw.
Proof.
  intros k r hr v hv.
  assert (h : 0 < r^2) by nra.
  assert (E : energy (k*r^2) (r^2) = initial k) by (unfold energy, initial; field; lra).
  split; [exact E|].
  pose proof (ratio_law (k*r^2) (r^2) v r h hv hr) as M.
  unfold mulR, divR, sq in M. rewrite E, Rdiv_diag in M by lra.
  assert (J : gain 1 = share) by exact (proj2 (proj2 touch_law)).
  rewrite J in M. exact M.
Qed.

Theorem escape_law : EscapeLaw.
Proof.
  intros s hs. split.
  - intros F e he.
    destruct (F (share*e) (Rmult_lt_0_compat _ _ share_pos he)) as [N hN].
    exists N. intros n hn.
    destruct (envelope _ (hs n)) as [P [L U]].
    rewrite Rabs_right by lra.
    apply (Rmult_lt_reg_l share _ _ share_pos).
    eapply Rle_lt_trans; [exact L|]. exact (proj1 (Rabs_def2 _ _ (hN n hn))).
  - intros F e he.
    destruct (F (e/3) ltac:(lra)) as [N hN].
    exists N. intros n hn.
    destruct (envelope _ (hs n)) as [P [L U]].
    pose proof (Rmult_lt_0_compat _ _ share_pos P).
    rewrite Rabs_right by lra.
    pose proof (Rabs_def2 _ _ (hN n hn)). lra.
Qed.

Theorem quarter_law : QuarterLaw.
Proof.
  intros E a ha r hr. unfold eqR, allowance, mulR, divR, sq, three, two. field. lra.
Qed.

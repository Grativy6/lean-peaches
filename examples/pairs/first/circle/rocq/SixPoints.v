From Stdlib Require Import Reals Psatz.
Open Scope R_scope.

Record Point := point { x : R; y : R; z : R }.
Record Coeff := coeff { a : R; b : R; c : R; d : R; e : R; f : R }.
Definition value q v :=
  a q*(x v)^2 + b q*(y v)^2 + c q*(z v)^2 +
  d q*x v*y v + e q*x v*z v + f q*y v*z v.

Inductive Region := Circle | Plane | Space.
Definition allPoint (P : Point -> Prop) := forall v, P v.
Definition somePoint (P : Point -> Prop) := exists v, P v.
Definition allScale (P : R -> Prop) := forall t, P t.
Definition allCoeff (P : Coeff -> Prop) := forall q, P q.
Definition allRegion (P : Region -> Prop) := forall g, P g.
Definition eqR (u v : R) := u=v.
Definition zero := 0.
Definition two := 2.
Definition mul (u v : R) := u*v.
Definition add (u v : R) := u+v.
Definition both (p q : Prop) := p /\ q.
Definition implies (p q : Prop) := p -> q.
Definition iffP (p q : Prop) := p <-> q.
Definition deny (p : Prop) := ~p.
Definition planeOrMore g := match g with Circle => False | _ => True end.
Definition plane v := 2*x v + 2*y v + z v = 9.
Definition squared v := (x v-13/4)^2 + (y v-1)^2 + (z v-1/2)^2.
Definition ringPoint v :=
  (x v-13/4)*(2/3) + (y v-1)*(2/3) + (z v-1/2)*(1/3) = 0 /\
  sqrt (squared v) = 3*sqrt 5/4.
Definition member g v := match g with Circle => ringPoint v | Plane => plane v | Space => True end.
Definition original v := x v/2.
Definition edited v := x v/2 +
  (2*((x v)^2+(y v)^2+(z v)^2) - x v*(2*x v+2*y v+z v)).
Definition residual v := edited v - original v.
Definition scale t v := point (t*x v) (t*y v) (t*z v).
Definition cubic v := residual v * (x v - 4*z v).
Definition pA := point (9/2) 0 0.
Definition pB := point (9/4) (9/4) 0.
Definition pC := point (18/5) 0 (9/5).
Definition pD := point 2 2 1.
Definition pE := point 4 1 (-1).
Definition extra := point 4 0 1.
Definition missed := point 0 0 9.
Definition someScale (P : R -> Prop) := exists t, P t.
Definition samePoint (p q : Point) := p=q.
Definition planeEdit v := original v + (2*x v+2*y v+z v-9).
Definition origin := point 0 0 0.

Definition FailureLaw : Prop :=
allRegion (fun g => implies (planeOrMore g)
  (somePoint (fun v => both (member g v)
    (both (eqR (original v) two) (eqR (edited v) zero)))))
.

Definition PointLaw : Prop :=
both (plane extra) (both (eqR (original extra) two) (eqR (edited extra) zero))
.

Definition PlaneLaw : Prop :=
allPoint (fun v => implies (plane v)
  (iffP (eqR (edited v) (original v)) (ringPoint v)))
.

Definition ScaleLaw : Prop :=
allPoint (fun v => implies (ringPoint v) (allScale (fun t =>
  eqR (edited (scale t v)) (original (scale t v)))))
.

Definition FiveLaw : Prop :=
both (ringPoint pA) (both (ringPoint pB) (both (ringPoint pC)
  (both (ringPoint pD) (ringPoint pE))))
.

Definition vanishes : Coeff -> Prop :=
fun q => both (eqR (value q pA) zero) (both (eqR (value q pB) zero)
  (both (eqR (value q pC) zero) (both (eqR (value q pD) zero)
    (eqR (value q pE) zero))))
.

Definition ResidualLaw : Prop :=
allCoeff (fun q => implies (vanishes q) (allPoint (fun v =>
  eqR (add (mul two (value q v)) (mul (value q extra) (residual v))) zero)))
.

Definition forces : Point -> Prop :=
fun w => allCoeff (fun q => implies (vanishes q)
  (implies (eqR (value q w) zero) (allPoint (fun v => eqR (value q v) zero))))
.

Definition SixthLaw : Prop :=
allPoint (fun w => iffP (forces w) (deny (eqR (residual w) zero)))
.

Definition EnoughLaw : Prop :=
forces extra
.

Definition CubicLaw : Prop :=
both (allPoint (fun v => implies (ringPoint v)
  (allScale (fun t => eqR (cubic (scale t v)) zero))))
  (both (allScale (fun t => eqR (cubic (scale t extra)) zero))
    (both (plane missed) (deny (eqR (cubic missed) zero))))
.

Definition swept : Point -> Prop :=
fun v => somePoint (fun b => both (ringPoint b)
  (someScale (fun t => samePoint v (scale t b))))
.

Definition ConeLaw : Prop :=
allPoint (fun v => iffP (eqR (residual v) zero) (swept v))
.

Definition ChoiceLaw : Prop :=
allPoint (fun v => iffP (forces v) (deny (swept v)))
.

Definition AffineLaw : Prop :=
both (allPoint (fun v => implies (plane v) (eqR (planeEdit v) (original v))))
     (deny (eqR (planeEdit origin) (original origin)))
.

Theorem point_law : PointLaw.
Proof.
  unfold PointLaw, both, plane, eqR, two, zero, original, edited, extra. cbn. repeat split; lra.
Qed.

Theorem failure_law : FailureLaw.
Proof.
  intros g scope. exists extra. destruct point_law as [atPlane values].
  split; [destruct g; cbn in *; tauto | exact values].
Qed.

Lemma plane_eq v :
  plane v <-> (x v-13/4)*(2/3) + (y v-1)*(2/3) + (z v-1/2)*(1/3) = 0.
Proof. unfold plane. split; intros; lra. Qed.

Theorem plane_law : PlaneLaw.
Proof.
  intros v on.
  assert (sq : 0 <= squared v).
  { unfold squared. apply Rplus_le_le_0_compat.
    - apply Rplus_le_le_0_compat; apply pow2_ge_0.
    - apply pow2_ge_0. }
  assert (identity : residual v = 2*(squared v - 45/16)).
  { unfold residual, edited, original, squared. unfold plane in on.
    replace (2*x v+2*y v+z v) with 9 by lra. nra. }
  pose proof (sqrt_def 5 ltac:(lra)) as base.
  pose proof (sqrt_pos 5) as nonneg.
  pose proof (sqrt_def _ sq) as root.
  pose proof (sqrt_pos (squared v)) as pos.
  unfold iffP, eqR, ringPoint. unfold residual in identity.
  split.
  - intro same. split; [exact (proj1 (plane_eq _) on)|]. nra.
  - intros [_ h]. nra.
Qed.

Theorem scale_law : ScaleLaw.
Proof.
  intros v on t.
  pose proof (proj2 (plane_law v (proj2 (plane_eq v) (proj1 on))) on) as equal.
  unfold eqR, edited, original, scale in *. cbn [x y z].
  replace (2*((t*x v)^2+(t*y v)^2+(t*z v)^2) - t*x v*(2*(t*x v)+2*(t*y v)+t*z v))
    with (t^2*(2*((x v)^2+(y v)^2+(z v)^2)-x v*(2*x v+2*y v+z v))) by ring.
  replace (2*((x v)^2+(y v)^2+(z v)^2)-x v*(2*x v+2*y v+z v)) with 0 by lra.
  rewrite Rmult_0_r, Rplus_0_r. reflexivity.
Qed.

Theorem five_law : FiveLaw.
Proof.
  assert (criterion : forall v, plane v -> edited v = original v -> ringPoint v).
  { intros v p. exact (proj1 (plane_law v p)). }
  unfold FiveLaw, both.
  repeat apply conj; apply criterion; unfold plane, edited, original, pA,pB,pC,pD,pE; cbn; lra.
Qed.

Theorem residual_law : ResidualLaw.
Proof.
  intros [a0 b0 c0 d0 e0 f0] [ha [hb [hc [hd he]]]] v.
  unfold eqR, value, pA,pB,pC,pD,pE,zero in ha,hb,hc,hd,he. cbn in *.
  assert (aa : a0=0) by lra. assert (bb : b0= -2*e0) by lra.
  assert (cc : c0= -2*e0) by lra. assert (dd : d0=2*e0) by lra.
  assert (ff : f0=0) by lra.
  subst a0 b0 c0 d0 f0. unfold eqR, add, mul, zero, two, value, residual, original, edited, extra.
  cbn. ring.
Qed.

Definition rival := coeff 0 2 2 (-2) (-1) 0.

Lemma as_form v : value rival v = residual v.
Proof. unfold value, rival, residual, edited, original. cbn. ring. Qed.

Lemma rival_five : vanishes rival.
Proof.
  unfold vanishes, both, eqR, value, pA,pB,pC,pD,pE,zero,rival.
  cbn. repeat split; lra.
Qed.

Lemma off : residual extra <> zero.
Proof. unfold residual, extra, edited, original, zero. cbn. lra. Qed.

Theorem sixth_law : SixthLaw.
Proof.
  intro w. split.
  - intros yes eq. apply off. rewrite <- as_form.
    apply (yes rival rival_five); unfold eqR. now rewrite as_form.
  - intros outside q five pass v.
    pose proof (residual_law q five w) as h.
    pose proof (residual_law q five v) as g.
    unfold eqR, mul, add, two, zero, deny in *.
    assert (z : value q extra * residual w = 0) by lra.
    destruct (Rmult_integral _ _ z) as [done|bad]; [rewrite done in g; lra|contradiction].
Qed.

Theorem enough_law : EnoughLaw.
Proof. exact (proj2 (sixth_law extra) off). Qed.

Theorem cubic_law : CubicLaw.
Proof.
  split.
  - intros v on t. unfold eqR, cubic, residual, zero.
    pose proof (scale_law v on t) as h. unfold eqR in h. rewrite h. ring.
  - split.
    + intro t. unfold eqR, cubic, scale, zero, extra. cbn. ring.
    + unfold both, plane, deny, eqR, cubic, missed, residual, edited, original, zero. cbn.
      split; nra.
Qed.

Lemma scale_residual v t :
    residual (scale t v) = t^2 * residual v.
Proof. unfold residual, scale, edited, original. cbn [x y z]. ring. Qed.

Theorem cone_law : ConeLaw.
Proof.
  intro v. split.
  - intro hit. unfold eqR, zero in hit.
    set (l:=2*x v+2*y v+z v).
    destruct (Req_dec l 0) as [none|nz].
    + exists pA. split; [exact (proj1 five_law)|]. exists 0.
      unfold residual, edited, original in hit. unfold l in none.
      rewrite none in hit.
      assert (sum : (x v)^2+(y v)^2+(z v)^2=0) by lra.
      pose proof (pow2_ge_0 (x v)) as hx. pose proof (pow2_ge_0 (y v)) as hy.
      pose proof (pow2_ge_0 (z v)) as hz.
      unfold samePoint, scale, pA. destruct v as [u w h]. cbn [x y z] in *.
      f_equal; nra.
    + exists (scale (9/l) v). split.
      * assert (on : plane (scale (9/l) v)).
        { unfold plane, scale. cbn [x y z].
          replace (2*(9/l*x v)+2*(9/l*y v)+9/l*z v) with (9/l*l) by (unfold l;ring).
          field. assumption. }
        apply (proj1 (plane_law _ on)). apply Rminus_diag_uniq.
        change (residual (scale (9/l) v) = 0). rewrite scale_residual, hit. ring.
      * exists (l/9). unfold samePoint, scale.
        destruct v as [u w h]. cbn [x y z] in *. f_equal; field; assumption.
  - intros [b [on [t same]]].
    unfold samePoint in same. subst v. unfold eqR, residual, zero.
    pose proof (scale_law b on t) as e. unfold eqR in e. now rewrite e, Rminus_diag.
Qed.

Theorem choice_law : ChoiceLaw.
Proof.
  intro v. unfold iffP, deny.
  rewrite (sixth_law v). unfold deny. rewrite (cone_law v). reflexivity.
Qed.

Theorem affine_law : AffineLaw.
Proof.
  split.
  - intros v h. unfold plane in h. unfold planeEdit, eqR. lra.
  - unfold deny, eqR, planeEdit, origin, original. cbn. lra.
Qed.

From Stdlib Require Import Reals Psatz Classical_Prop Description.
Require Import SixPoints.
Open Scope R_scope.

Definition allType (p : Type -> Prop) := forall X, p X.
Definition allOf (X : Type) (p : X -> Prop) := forall x, p x.
Definition allMap (X Z : Type) (p : (X -> Z) -> Prop) := forall f, p f.
Definition allSignal (X : Type) (p : (X -> R) -> Prop) := forall f, p f.
Definition allR (p : R -> Prop) := forall x, p x.
Definition different (X : Type) (x y : X) := x<>y.
Definition either (p q : Prop) := p \/ q.
Definition leR (x y : R) := x <= y.
Definition ltR (x y : R) := x < y.
Definition distance (x y : R) := Rabs (x-y).
Definition mag := Rabs.
Definition one := 1.
Definition reachable (X : Type) (f : X -> R) (e : R) :=
  { y : R | exists x : X, distance (f x) y <= e }.
Definition exactMeter (X Z : Type) (f : X -> R) (ask : X -> Z) (e : R) :=
  exists read : reachable X f e -> Z, forall r x,
    distance (f x) (proj1_sig r) <= e -> read r = ask x.
Definition named w (flag : bool) := if flag then edited w else original w.
Definition identified w e := exactMeter bool bool (named w) (fun i => i) e.
Definition scalarReader (u v e t : R) := exists read : R -> R,
  forall a y : R, Rabs (a*u-y)<=e -> Rabs (a*v-read y)<=t.
Definition probeReader (w v : Point) (e t : R) := exists read : R -> R,
  forall (q : Coeff) (y : R), vanishes q -> Rabs (value q w-y)<=e -> Rabs (value q v-read y)<=t.

Definition Scalar := R.
Definition aMid (x y : R) := (x+y)/2.
Definition multiple := 81.

Definition ClosedLaw : Prop :=
allType (fun X => allType (fun Z =>
  allSignal X (fun f => allMap X Z (fun ask => allR (fun eps =>
    iffP (exactMeter X Z f ask eps)
      (allOf X (fun u => allOf X (fun v => implies (different Z (ask u) (ask v))
        (ltR (mul two eps) (distance (f u) (f v)))))))))))
.

Definition TouchLaw : Prop :=
allR (fun a => allR (fun b => allR (fun eps =>
  iffP (leR (distance a b) (mul two eps))
       (both (leR (distance a (aMid a b)) eps) (leR (distance b (aMid a b)) eps)))))
.

Definition NamedLaw : Prop :=
allPoint (fun w => allR (fun eps =>
  iffP (identified w eps) (ltR (mul two eps) (mag (residual w)))))
.

Definition BoundaryLaw : Prop :=
allR (fun eps => iffP (identified extra eps) (ltR eps one))
.

Definition ScaledLaw : Prop :=
allR (fun k => allR (fun eps =>
  iffP (identified (scale k extra) eps) (ltR eps (mul k k))))
.

Definition price : Scalar -> Scalar -> Scalar -> Scalar -> Prop :=
fun u v eps tol =>
  either (eqR v zero)
    (both (deny (eqR u zero)) (leR (mul eps (mag v)) (mul tol (mag u))))
.

Definition SharpLaw : Prop :=
allR (fun u => allR (fun v => allR (fun eps => allR (fun tol =>
  implies (leR zero eps) (implies (leR zero tol)
    (iffP (scalarReader u v eps tol) (price u v eps tol)))))))
.

Definition ModelLaw : Prop :=
allPoint (fun w => allPoint (fun v => allR (fun eps => allR (fun tol =>
  iffP (probeReader w v eps tol) (scalarReader (residual w) (residual v) eps tol)))))
.

Definition TransferLaw : Prop :=
allPoint (fun w => allPoint (fun v => allR (fun eps => allR (fun tol =>
  implies (leR zero eps) (implies (leR zero tol)
    (iffP (probeReader w v eps tol) (price (residual w) (residual v) eps tol)))))))
.

Definition NoisyLaw : Prop :=
allPoint (fun w => allPoint (fun v => allR (fun eps =>
  implies (ltR zero eps)
    (iffP (probeReader w v eps zero) (swept v)))))
.

Definition EightyOneLaw : Prop :=
allR (fun eps => allR (fun tol =>
  implies (leR zero eps) (implies (leR zero tol)
    (iffP (probeReader extra missed eps tol) (leR (mul multiple eps) tol)))))
.

Lemma interval a b e : distance a b <= e <-> -e <= a-b <= e.
Proof.
  unfold distance. split; [|apply Rabs_le].
  intro h. pose proof (Rle_abs (a-b)). pose proof (Rle_abs (-(a-b))) as inv.
  rewrite Rabs_Ropp in inv. lra.
Qed.

Theorem touch_law : TouchLaw.
Proof.
  intros a b e. unfold iffP, both, leR, mul, two, aMid.
  rewrite !interval. lra.
Qed.

Theorem closed_law : ClosedLaw.
Proof.
  intros X Z f ask eps. split.
  - intros [read exact] u v diff.
    unfold ltR. apply Rnot_le_lt. intro near.
    destruct (proj1 (touch_law _ _ _) near) as [l r].
    set (t := exist (fun y => exists x, distance (f x) y <= eps)
                    (aMid (f u) (f v)) (ex_intro _ u l)).
    apply diff. exact (eq_trans (eq_sym (exact t u l)) (exact t v r)).
  - intro separate.
    assert (same : forall u v y, distance (f u) y <= eps ->
                      distance (f v) y <= eps -> ask u = ask v).
    { intros u v y p q. apply NNPP. intro diff.
      pose proof (separate u v diff) as far.
      unfold ltR,mul,two in far. apply (Rlt_not_le _ _ far).
      rewrite interval in *. lra. }
    set (matches := fun r : reachable X f eps => fun val : Z =>
      forall x, distance (f x) (proj1_sig r) <= eps -> val=ask x).
    assert (unique : forall r, exists! val, matches r val).
    { intros [y [u fits]]. exists (ask u). split.
      - intros x ok. exact (same u x y fits ok).
      - intros other ok. symmetry. exact (ok u fits). }
    exists (fun r => proj1_sig (constructive_definite_description (matches r) (unique r))).
    intro r. exact (proj2_sig (constructive_definite_description (matches r) (unique r))).
Qed.

Theorem named_law : NamedLaw.
Proof.
  intros w eps. split.
  - intro good. exact (proj1 (closed_law _ _ _ _ _) good true false ltac:(discriminate)).
  - intro gap. apply (proj2 (closed_law _ _ _ _ _)).
    intros [|] [|] ne; try (exfalso; apply ne; reflexivity).
    + exact gap.
    + unfold ltR,distance,named. unfold ltR,mag,residual in gap.
      replace (original w-edited w) with (-(edited w-original w)) by ring.
      now rewrite Rabs_Ropp.
Qed.

Lemma at_extra : residual extra = -2.
Proof. unfold residual, edited, original, extra. cbn. lra. Qed.

Theorem boundary_law : BoundaryLaw.
Proof.
  intro eps. unfold iffP. rewrite (named_law _ _).
  unfold ltR,mag,one,two,mul. rewrite at_extra,Rabs_left by lra. lra.
Qed.

Theorem scaled_law : ScaledLaw.
Proof.
  intros k eps. unfold iffP. rewrite (named_law _ _).
  unfold ltR,mag,two,mul. rewrite scale_residual,at_extra,Rabs_mult.
  rewrite (Rabs_left (-2)) by lra. rewrite (Rabs_right (k^2)) by nra. nra.
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  intros u v eps tol he ht. unfold leR, zero in he,ht.
  split.
  - intros [read ok]. destruct (Req_dec v 0) as [z | nz]; [now left|]. right.
    assert (nonzero : u<>0).
    { intro eq. subst u.
      specialize (ok ((read 0+tol+1)/v) 0).
      rewrite Rmult_0_r,Rminus_0_r,Rabs_R0 in ok.
      specialize (ok he).
      replace ((read 0+tol+1)/v*v) with (read 0+tol+1) in ok by (field; assumption).
      pose proof (Rle_abs (read 0+tol+1-read 0)). lra. }
    split; [exact nonzero|]. unfold leR,mul,mag.
    set (a:=eps/u).
    assert (edge : a*u=eps) by (unfold a; field; assumption).
    assert (top : Rabs (a*v-read 0) <= tol).
    { apply ok. rewrite edge,Rminus_0_r,Rabs_right; lra. }
    assert (bottom : Rabs (-a*v-read 0) <= tol).
    { apply ok. rewrite Ropp_mult_distr_l_reverse, edge,Rminus_0_r,Rabs_Ropp,Rabs_right; lra. }
    apply (proj1 (interval (a*v) (read 0) tol)) in top.
    apply (proj1 (interval (-a*v) (read 0) tol)) in bottom.
    assert (bound : Rabs (a*v)<=tol) by (apply Rabs_le; lra).
    replace (eps*Rabs v) with (Rabs (a*v)*Rabs u).
    + apply Rmult_le_compat_r; [apply Rabs_pos|assumption].
    + rewrite Rabs_mult.
      replace (Rabs a * Rabs v * Rabs u) with (Rabs a * Rabs u * Rabs v) by ring.
      rewrite <-Rabs_mult,edge,Rabs_right by lra. reflexivity.
  - intros [z|[nz room]].
    + unfold eqR,zero in z. subst v. exists (fun _ => 0).
      intros a y _. rewrite Rmult_0_r,Rminus_0_r,Rabs_R0. assumption.
    + unfold eqR,zero,deny in nz. unfold leR,mul,mag in room.
      exists (fun y => y*v/u). intros a y near.
      apply (Rmult_le_reg_r (Rabs u)); [exact (Rabs_pos_lt u nz)|].
      rewrite <- Rabs_mult.
      replace ((a*v-y*v/u)*u) with ((a*u-y)*v) by (field;assumption).
      rewrite Rabs_mult. eapply Rle_trans; [apply Rmult_le_compat_r; [apply Rabs_pos|exact near]|exact room].
Qed.

Definition form a := coeff 0 (2*a) (2*a) (-2*a) (-a) 0.

Lemma realizes a p : value (form a) p = a*residual p.
Proof. rewrite <-as_form. unfold value,form,rival. cbn. ring. Qed.

Lemma fits a : vanishes (form a).
Proof.
  assert (atZero : forall p, eqR (value rival p) zero -> eqR (value (form a) p) zero).
  { intros p h. unfold eqR,zero in *. now rewrite realizes, <-as_form, h, Rmult_0_r. }
  destruct rival_five as [ha [hb [hc [hd he]]]].
  unfold vanishes, both. repeat split; now apply atZero.
Qed.

Theorem model_law : ModelLaw.
Proof.
  intros w v eps tol. split.
  - intros [read ok]. exists read. intros a y near.
    specialize (ok (form a) y (fits a)). now rewrite !realizes in ok; apply ok.
  - intros [read ok]. exists read. intros q y five near.
    assert (factor : forall s, value q s = (-value q extra/2)*residual s).
    { intro s. pose proof (residual_law _ five s) as h.
      unfold eqR, add, mul, two, zero in h. lra. }
    rewrite factor in near |- *. exact (ok _ _ near).
Qed.

Theorem transfer_law : TransferLaw.
Proof.
  intros w v eps tol he ht.
  exact (iff_trans (model_law w v eps tol) (sharp_law _ _ eps tol he ht)).
Qed.

Theorem noisy_law : NoisyLaw.
Proof.
  intros w v eps pos. unfold ltR, zero in pos.
  assert (he : leR zero eps) by (unfold leR, zero; lra).
  unfold iffP. rewrite (transfer_law w v eps zero he (Rle_refl _)), <- (cone_law v).
  split; [|intro eq; now left]. intros [z|[_ bad]]; [assumption|].
  destruct (Req_dec (residual v) 0) as [z|nz]; [assumption|].
  pose proof (Rmult_lt_0_compat eps _ pos (Rabs_pos_lt _ nz)).
  unfold leR, mul, mag, zero in bad. lra.
Qed.

Theorem eighty_one_law : EightyOneLaw.
Proof.
  intros eps tol he ht.
  assert (far : residual missed=162) by (unfold residual, missed, edited, original; cbn; lra).
  unfold iffP. rewrite (transfer_law _ _ _ _ he ht).
  unfold price, either, both, deny, eqR, mul, mag, zero, multiple, leR.
  rewrite at_extra,far,(Rabs_right 162),(Rabs_left (-2)) by lra.
  lra.
Qed.

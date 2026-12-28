From Stdlib Require Import Reals Psatz.
Open Scope R_scope.

Definition eqN (a b : nat) := a = b.
Definition eqB (a b : bool) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition Scalar := R.
Definition allR (p : Scalar -> Prop) := forall t, p t.
Definition eqR (a b : Scalar) := a = b.
Definition ltR (a b : Scalar) := a < b.
Definition addR (a b : Scalar) := a+b.
Definition subR (a b : Scalar) := a-b.
Definition mulR (a b : Scalar) := a*b.
Definition sqR (a : Scalar) := a^2.
Definition ratioG := (1 + sqrt 5)/2.
Definition r0 : Scalar := 0.
Definition r1 : Scalar := 1.
Definition r2 : Scalar := 2.
Definition r4 : Scalar := 4.
Definition circle := PI.
Definition sine := sin.
Definition inWindow (t:R) := PI - PI/4 < t /\ t < PI.
Inductive Route := r235 | r253 | r325 | r352 | r523 | r532.
Definition each (p:Route -> Prop) := forall r, p r.
Definition same (r s:Route) := r = s.
Definition vec := (R * R)%type.
Definition axis (t:R) := (cos t,sin t).
Definition plusV (a b:vec) := (fst a + fst b, snd a + snd b).
Definition wedge (a b:vec) := fst a * snd b - snd a * fst b.
Definition area (u v w:vec) :=
 (wedge u (plusV u v) + wedge (plusV u v) (plusV (plusV u v) w))/2.
Definition measure (t:R) (r:Route) :=
 let u := axis t in let v := axis (2*t) in let w := axis (3*t) in
 (match r with
 | r235 => area u v w | r253 => area u w v | r325 => area v u w
 | r352 => area v w u | r523 => area w u v | r532 => area w v u
 end) - area u v w.
Definition classOf (r:Route) : nat :=
 match r with r235 => 0 | r253 | r325 => 1 | r352 | r523 => 2 | r532 => 3 end%nat.
Definition bit (r:Route) := match r with r235 | r253 | r523 => true | _ => false end.
Definition leftTie := r253.
Definition rightTie := r325.

Definition MatchEdge : Scalar -> Prop :=
fun x => eqR (addR (addR r1 (sqR (subR r1 x))) (sqR x)) r4
.

Definition Angle : Scalar -> Scalar :=
fun x => mulR circle (subR r4 (mulR r2 x))
.

Definition Readable : Scalar -> Prop :=
fun t => each (fun r => each (fun s => implies (eqR (measure t r) (measure t s))
  (implies (eqB (bit r) (bit s)) (same r s))))
.

Definition EdgeLaw : Prop :=
allR (fun x => implies (ltR r0 x) (iffP (MatchEdge x) (eqR x ratioG)))
.

Definition WindowLaw : Prop :=
inWindow (Angle ratioG)
.

Definition TieLaw : Prop :=
allR (fun t => both (eqR (measure t leftTie) (measure t rightTie))
  (negP (eqB (bit leftTie) (bit rightTie))))
.

Definition ClassesLaw : Prop :=
allR (fun t => implies (inWindow t) (each (fun r => each (fun s =>
  iffP (eqR (measure t r) (measure t s)) (eqN (classOf r) (classOf s))))))
.

Definition BitLaw : Prop :=
allR (fun t => implies (inWindow t) (Readable t))
.

Definition CarryLaw : Prop :=
allR (fun x => implies (ltR r0 x) (implies (MatchEdge x) (Readable (Angle x))))
.

Definition ExactLaw : Prop :=
allR (fun t => iffP (Readable t)
  (both (negP (eqR (sine t) r0))
    (both (negP (eqR (sine (mulR r2 t)) r0))
          (negP (eqR (addR (sine t) (sine (mulR r2 t))) r0)))))
.

Theorem edge_law : EdgeLaw.
Proof.
  unfold EdgeLaw, allR, implies, ltR, r0, iffP, MatchEdge, eqR, addR, sqR, r1, subR, r4, ratioG.
  intros x pos. pose proof (sqrt_pos 5). pose proof (sqrt_sqrt 5 ltac:(lra)).
  split; [intro eq | intros ->; nra].
  assert (h : (2*x - (1 + sqrt 5)) * (2*x - (1 - sqrt 5)) = 0) by nra.
  destruct (Rmult_integral _ _ h); nra.
Qed.

Theorem window_law : WindowLaw.
Proof.
  unfold WindowLaw, inWindow, Angle, ratioG, mulR, subR, circle, r4, r2.
  pose proof PI_RGT_0. pose proof (sqrt_pos 5). pose proof (sqrt_sqrt 5 ltac:(lra)).
  assert (2 < sqrt 5 < 9/4) by nra.
  split; nra.
Qed.

Definition score (a c:R) (r:Route) : R :=
 match r with r235 => 0 | r253 | r325 => -a | r352 | r523 => -a-c | r532 => -a-a-c end.

Lemma chord : forall t u, wedge (axis t) (axis u) = sin (u-t).
Proof. intros. unfold wedge, axis. simpl. rewrite sin_minus. ring. Qed.

Lemma evaluate : forall t r, measure t r = score (sin t) (sin (2*t)) r.
Proof.
  intros t r.
  assert (a : wedge (axis t) (axis (2*t)) = sin t)
    by (rewrite chord; replace (2*t-t) with t by ring; reflexivity).
  assert (b : wedge (axis (2*t)) (axis (3*t)) = sin t)
    by (rewrite chord; replace (3*t-2*t) with t by ring; reflexivity).
  assert (c : wedge (axis t) (axis (3*t)) = sin (2*t))
    by (rewrite chord; replace (3*t-t) with (2*t) by ring; reflexivity).
  destruct r; unfold measure, score, area, plusV, wedge in *; cbn [fst snd]; lra.
Qed.

Theorem tie_law : TieLaw.
Proof.
  intros t. split; [unfold eqR; now rewrite !evaluate | discriminate].
Qed.

Lemma strict : forall t, inWindow t ->
  0 < sin t /\ sin t < - sin (2*t) /\ - sin (2*t) < 2*sin t.
Proof.
  intros t [lo hi]. pose proof PI_RGT_0.
  pose proof (sin_gt_0 t ltac:(lra) hi) as a.
  pose proof (cos_decreasing_1 (PI-PI/4) t ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) lo) as u.
  pose proof (cos_decreasing_1 t PI ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) hi) as v.
  rewrite cos_PI in v. rewrite cos_minus, cos_PI, sin_PI, cos_PI4 in u.
  pose proof (sqrt_pos 2). pose proof (sqrt_sqrt 2 ltac:(lra)).
  assert (s : 0 < sqrt 2 < 2) by nra.
  assert (z : 1/2 < 1/sqrt 2).
  { apply Rmult_lt_reg_r with (sqrt 2); [lra |].
    replace (1 / sqrt 2 * sqrt 2) with 1 by (field; lra). lra. }
  rewrite sin_2a. split; [assumption|]. split; nra.
Qed.

Theorem classes_law : ClassesLaw.
Proof.
  intros t ok r s. destruct (strict t ok) as [p [lo hi]].
  unfold iffP, eqR, eqN. rewrite !evaluate.
  destruct r, s; cbn [score classOf]; split; intro e; first [reflexivity|discriminate|lra].
Qed.

Theorem bit_law : BitLaw.
Proof.
  intros t ok r s eq be. apply (classes_law t ok r s) in eq.
  destruct r,s; first [reflexivity|discriminate].
Qed.

Theorem carry_law : CarryLaw.
Proof.
  intros x pos h. pose proof (proj1 (edge_law x pos) h) as e. unfold eqR in e.
  rewrite e. exact (bit_law _ window_law).
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intro t. unfold iffP, Readable, each, implies, eqR, eqB, same, both, negP, sine, mulR, addR, r2, r0.
  split.
  - intro key. repeat split; intro bad.
    + assert (e : r235 = r253) by (apply key; [rewrite !evaluate; cbn [score]; lra | reflexivity]). discriminate.
    + assert (e : r253 = r523) by (apply key; [rewrite !evaluate; cbn [score]; lra | reflexivity]). discriminate.
    + assert (e : r235 = r523) by (apply key; [rewrite !evaluate; cbn [score]; lra | reflexivity]). discriminate.
  - intros [a [b c]] r s eq be. rewrite !evaluate in eq.
    destruct r,s; cbn [score] in eq; first [reflexivity|discriminate|lra].
Qed.

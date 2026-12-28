From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius.
Import ListNotations.

Definition times (a b : nat) := a*b.
Definition lead (b : bool) (s : Seen) (i : nat) :=
  match i with O => b | S j => s j end.
Definition tail (s : Seen) : Seen := fun i => s (S i).
Fixpoint mass (n : nat) (f : Rule) : nat :=
  match n with
  | O => f empty
  | S k => mass k (fun s => f (lead false s)) + mass k (fun s => f (lead true s))
  end.
Fixpoint volume (n k : nat) {struct n} : nat :=
  match n,k with
  | O,_ => 1
  | S _,O => 1
  | S i,S j => volume i (S j) + volume i j
  end.
Definition ball n k x y := if Dist n x y <=? k then 1 else 0.
Fixpoint score n k (r : Frame) (s : Seen) :=
  match r with
  | [] => 0
  | x::xs => ball n k x s + score n k xs s
  end.
Definition load n r k := score n k (empty::r).
Definition stableOn (n : nat) (f : Rule) :=
  forall x y, (forall i,i<n -> x i=y i) -> f x=f y.

Definition MassLaw : Prop :=
allN (fun n => allFrame (fun r => allN (fun k =>
  eqN (mass n (load n r k)) (times (successor (size r)) (volume n k)))))
.

Definition BoundLaw : Prop :=
allN (fun n => allFrame (fun r => allN (fun k =>
  implies (Covers n r k) (leN (power n) (times (successor (size r)) (volume n k))))))
.

Definition TightLaw : Prop :=
allN (fun n => allFrame (fun r => allN (fun k =>
  implies (eqN (power n) (times (successor (size r)) (volume n k)))
    (iffP (Covers n r k) (allSeen (fun x => eqN (load n r k x) one))))))
.

Definition BallLaw : Prop :=
allN (fun n => eqN (volume n one) (successor n))
.

Definition FloorLaw : Prop :=
allN (fun n => allN (fun m => implies (Tailored n m zero zero one)
  (leN (power n) (times (successor m) (successor n)))))
.

Lemma gap_lead n x b s :
    gap (S n) x (lead b s) = gap n (tail x) s + (if x 0 && negb b then 1 else 0) /\
    gap (S n) (lead b s) x = gap n s (tail x) + (if b && negb (x 0) then 1 else 0).
Proof.
  induction n. split;reflexivity.
  destruct IHn as [h j]. unfold gap in *.
  split.
  - change (count (S n) (fun i => x i && negb (lead b s i)) +
      (if x (S n) && negb (s n) then 1 else 0) =
        count n (fun i => x (S i) && negb (s i)) + (if x (S n) && negb (s n) then 1 else 0) +
        (if x 0 && negb b then 1 else 0)).
    rewrite h. unfold tail. lia.
  - change (count (S n) (fun i => lead b s i && negb (x i)) +
      (if s n && negb (x (S n)) then 1 else 0) =
        count n (fun i => s i && negb (x (S i))) + (if s n && negb (x (S n)) then 1 else 0) +
        (if b && negb (x 0) then 1 else 0)).
    rewrite j. unfold tail. lia.
Qed.
Lemma dist_lead n x b s :
    Dist (S n) x (lead b s)=Dist n (tail x) s + (if Bool.eqb (x 0) b then 0 else 1).
Proof.
  destruct (gap_lead n x b s) as [u v].
  unfold Dist,addN. rewrite u,v. destruct (x 0),b;cbn [Bool.eqb negb andb];lia.
Qed.
Lemma mass_add n (f g : Rule) :
    mass n (fun s => f s + g s) = mass n f + mass n g.
Proof.
  revert f g. induction n as [|n ih];intros f g. reflexivity.
  cbn [mass]. rewrite (ih (fun s => f (lead false s)) (fun s => g (lead false s))),
    (ih (fun s => f (lead true s)) (fun s => g (lead true s))). lia.
Qed.
Lemma constant_mass n k : mass n (fun _ => k) = power n * k.
Proof.
  unfold power. induction n as [|n h]. cbn [mass Nat.pow]. lia.
  cbn [mass]. rewrite h,Nat.pow_succ_r by lia. nia.
Qed.
Lemma mass_ge n (f g : Rule) (h : forall x, f x <= g x) : mass n f <= mass n g.
Proof.
  revert f g h. induction n as [|n ih];intros f g h. apply h.
  cbn [mass]. apply Nat.add_le_mono;apply ih;intro s;apply h.
Qed.
Lemma mass_ext n (f g : Rule) (h : forall x,f x=g x) : mass n f=mass n g.
Proof.
  apply Nat.le_antisymm;apply mass_ge; intro x; rewrite h;lia.
Qed.
Lemma ball_side n k x b : mass n (fun s => ball (S n) k x (lead b s)) =
    if Bool.eqb (x 0) b then mass n (ball n k (tail x))
    else match k with O => 0 | S j => mass n (ball n j (tail x)) end.
Proof.
  destruct (Bool.eqb (x 0) b) eqn:E.
  - apply mass_ext. intro y. unfold ball. now rewrite dist_lead,E,Nat.add_0_r.
  - destruct k as [|k].
    + transitivity (mass n (fun _=>0)). 2:rewrite constant_mass;lia.
      apply mass_ext. intro y. unfold ball. rewrite dist_lead,E.
      destruct (Dist n (tail x) y + 1 <=? 0) eqn:q. apply Nat.leb_le in q. lia. reflexivity.
    + apply mass_ext. intro y. unfold ball. rewrite dist_lead,E.
      rewrite Nat.add_comm. reflexivity.
Qed.
Lemma one_mass n k x : mass n (ball n k x) = volume n k.
Proof.
  revert k x. induction n as [|n ih];intros k x. reflexivity.
  cbn [mass]. rewrite !ball_side.
  assert (z : volume n 0=1) by (destruct n;reflexivity).
  destruct (x 0),k;cbn [Bool.eqb];rewrite !ih;cbn [volume];try rewrite z;lia.
Qed.
Lemma score_mass n k r : mass n (score n k r) = length r * volume n k.
Proof.
  induction r as [|x xs h].
  - change (mass n (fun _ => 0)=0). rewrite constant_mass;lia.
  - change (mass n (fun s => ball n k x s + score n k xs s) = S (length xs)*volume n k).
    rewrite mass_add,one_mass,h. lia.
Qed.
Theorem mass_law : MassLaw.
Proof. intros n r k. exact (score_mass n k (empty::r)). Qed.
Lemma score_pos n k s r :
  1 <= score n k r s <-> exists x, In x r /\ Dist n x s<=k.
Proof.
  induction r as [|x xs ih].
  - split. cbn [score]. lia. intros [v [no _]]. contradiction.
  - cbn [score]. unfold ball at 1. destruct (Dist n x s <=? k)eqn:t.
    + apply Nat.leb_le in t. split. intro. exists x. split. now left. assumption. lia.
    + apply Nat.leb_gt in t. rewrite Nat.add_0_l,ih. split.
      * intros [y [m h]]. exists y. split. now right. assumption.
      * intros [y [[e|m] h]]. subst y. lia. exists y. auto.
Qed.
Lemma near_iff n k r s : Near n r s k <-> 1<=load n r k s.
Proof. symmetry. exact (score_pos n k s (empty::r)). Qed.
Theorem bound_law : BoundLaw.
Proof.
  intros n r k h.
  pose proof (mass_ge n (fun _ => 1) (load n r k) (fun s => proj1 (near_iff n k r s) (h s))) as j.
  rewrite constant_mass,Nat.mul_1_r in j. rewrite (mass_law n r k) in j. exact j.
Qed.
Lemma stable_score n k r : stableOn n (score n k r).
Proof.
  intros x y same.
  assert (e : forall s, Dist n s x = Dist n s y).
  { intro s. induction n as [|n ih]. reflexivity.
    rewrite !dist_step, same by lia. rewrite ih by (intros;apply same;lia). reflexivity. }
  induction r as [|a l ih]. reflexivity.
  cbn [score]. unfold ball. now rewrite ih,e.
Qed.
Lemma stable_side n f (h : stableOn (S n) f) b :
    stableOn n (fun x => f (lead b x)).
Proof.
  intros x y eq. apply h. intros [|i] hi. reflexivity.
  cbn [lead]. apply eq. lia.
Qed.
Lemma every_one n f (stable : stableOn n f) (each : forall s,1<=f s)
    (equal : mass n f=power n) s : f s=1.
Proof.
  revert f stable each equal s. induction n as [|n ih];intros f stable each equal s.
  - rewrite (stable s empty ltac:(intros;lia)). exact equal.
  - assert (low : forall b,power n<=mass n (fun x => f (lead b x))).
    { intro b. pose proof (mass_ge n (fun _=>1) (fun x=>f (lead b x)) (fun x=>each _)) as h.
      now rewrite constant_mass,Nat.mul_1_r in h. }
    assert (ok : forall b,mass n (fun x => f (lead b x))=power n).
    { intro b. cbn [mass] in equal. unfold power in *. rewrite Nat.pow_succ_r in equal by lia.
      pose proof (low false). pose proof (low true). destruct b;lia. }
    rewrite (stable s (lead (s 0) (tail s)) ltac:(intros [|i] m;reflexivity)).
    exact (ih _ (stable_side _ _ stable (s 0)) (fun _=>each _) (ok (s 0)) (tail s)).
Qed.
Theorem tight_law : TightLaw.
Proof.
  intros n r k eq. split.
  - intros h s.
    apply (every_one n _ (stable_score n k (empty::r))).
    + intro x. exact (proj1 (near_iff _ _ _ _) (h x)).
    + exact (eq_trans (mass_law n r k) (eq_sym eq)).
  - intros h s. apply (proj2 (near_iff _ _ _ _)). rewrite (h s). reflexivity.
Qed.
Theorem ball_law : BallLaw.
Proof.
  intro n. change (volume n 1=S n).
  induction n as [|n h]. reflexivity.
  assert (z:volume n 0=1) by (destruct n;reflexivity).
  cbn [volume]. rewrite h,z. lia.
Qed.
Theorem floor_law : FloorLaw.
Proof.
  intros n m h. destruct (proj1 (order_law n m 0 0 1) h)as [r [lim ok]].
  pose proof (proj1 (uniform_law n r 0 0 1) ok)as cover.
  pose proof (bound_law n r 1 cover)as bound. rewrite (ball_law n)in bound.
  unfold size,leN,successor,times in *. nia.
Qed.

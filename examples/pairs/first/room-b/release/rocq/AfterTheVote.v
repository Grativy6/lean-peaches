From Stdlib Require Import Reals Psatz.

Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition nextN (a : nat) := S a.
Definition zero := 0.
Open Scope R_scope.
Definition Scalar := R.
Definition Clock := nat -> nat -> nat -> R.
Definition Rates := nat -> nat -> R.
Definition allR (f : Scalar -> Prop) := forall x, f x.
Definition allM (p : Clock -> Prop) := forall m, p m.
Definition allW (p : Rates -> Prop) := forall w, p w.
Definition someW (p : Rates -> Prop) := exists w, p w.
Definition eqR (x y:R) := x = y.
Definition leR (x y:R) := x <= y.
Definition positiveR (x:R) := 0 < x.
Definition subtract (x y:R) := x-y.
Definition plusR (x y:R) := x+y.
Definition quotient (x y:R) := x/y.
Definition productR (x y:R) := x*y.
Definition masks (n:nat) : R := 2^n.
Fixpoint sumTo (n:nat) (f:nat -> R) : R :=
 match n with O => f O | S k => sumTo k f + f (S k) end.
Fixpoint choose (n k:nat) : R :=
 match n,k with
 | _,O => 1 | O,S _ => 0 | S m,S j => choose m j + choose m (S j)
 end.
Definition countRF (r f:nat) : R :=
 match r,f with O,O => 1 | S m,S j => choose m j | _,_ => 0 end.
Definition unitMass := 1.
Record table (M:Clock) : Prop := {
  start : M O O O = 1;
  nn : forall n r f, (r<=n)%nat -> 0 <= M n r f;
  support : forall n r f, (r<=n)%nat -> (r<f \/ (0<r /\ f=0))%nat -> M n r f = 0;
  toggle : forall n r, (r<=n)%nat -> forall f, (0<f<r)%nat ->
    INR f * M n r (S f) = INR (r-f) * M n r f;
  flow : forall n f, (f<=n)%nat ->
    M (S n) (S n) (S f) = sumTo n (fun r => M n r f - M (S n) r f)
}.
Definition legal (w:Rates) := w O O = 1 /\
 (forall n r, (r<=n)%nat -> 0<=w n r) /\
 (forall n r, (r<=n)%nat -> w n r = w (S n) r + w (S n) (S n)).
Definition past (w v:Rates) n :=
 legal v /\ forall t, (t<=n)%nat -> forall r, (r<=t)%nat -> v t r = w t r.
Definition size (r:nat) : R := match r with O => 1 | S n => 2^n end.
Definition heldMass (w:Rates) n h := sumTo n (fun r => size r * w h r).
Definition cellMass (w:Rates) n r f := countRF r f * w n r.

Definition Depart : Clock -> nat -> nat -> Scalar :=
fun c n h => subtract unitMass (sumTo n (fun r => sumTo r (fun f => c h r f)))
.

Definition Always : Rates -> nat -> Scalar -> Prop :=
fun w n x => allW (fun v => implies (past w v n)
 (allN (fun h => implies (leN n h) (leR x (v h zero)))))
.

Definition Next : Rates -> nat -> Scalar -> Prop :=
fun w n y => someW (fun v => both (past w v n) (eqR (v (nextN n) zero) y))
.

Definition TableLaw : Prop :=
allM (fun c => implies (table c) (allN (fun n => allN (fun h =>
 implies (leN n h) (implies (positiveR (Depart c n h)) (allN (fun r =>
 implies (leN r n) (allN (fun f =>
  eqR (quotient (subtract (c n r f) (c h r f)) (Depart c n h))
      (quotient (countRF r f) (masks n)))))))))))
.

Definition BeforeLaw : Prop :=
allW (fun w => implies (legal w) (allN (fun n => allN (fun h =>
 implies (leN n h) (allN (fun r => implies (leN r n) (allN (fun f =>
  eqR (cellMass w n r f) (plusR (cellMass w h r f)
   (productR (subtract unitMass (heldMass w n h)) (quotient (countRF r f) (masks n))))))))))))
.

Definition QuietLaw : Prop :=
allW (fun w => implies (legal w) (allN (fun n => allR (fun x =>
 iffP (Always w n x) (someN (fun j => both (leN j n)
  (leR (plusR x (w n j)) (w n zero))))))))
.

Definition RangeLaw : Prop :=
allW (fun w => implies (legal w) (allN (fun n => allR (fun y =>
 iffP (Next w n y) (both (leR y (w n zero))
  (allN (fun j => implies (leN j n) (leR (subtract (w n zero) y) (w n j)))))))))
.

Lemma sum_eq n f g : (forall i, (i<=n)%nat -> f i = g i) -> sumTo n f = sumTo n g.
Proof.
  induction n; cbn [sumTo]; intro h.
  - apply h; lia.
  - rewrite IHn, h; auto; intros; apply h; lia.
Qed.

Lemma scale_sum n f a : sumTo n (fun r => f r*a) = sumTo n f*a.
Proof. induction n; cbn [sumTo]; [reflexivity|rewrite IHn; ring]. Qed.

Lemma sum_minus n f g :
  sumTo n (fun r => f r-g r) = sumTo n f - sumTo n g.
Proof. induction n; cbn [sumTo]; [ring|rewrite IHn; ring]. Qed.

Lemma shift n f : sumTo (S n) f = f O + sumTo n (fun r => f (S r)).
Proof.
  induction n; [reflexivity|].
  change (sumTo (S n) f + f (S (S n)) = f O + sumTo (S n) (fun r=>f (S r))).
  rewrite IHn. cbn [sumTo]. ring.
Qed.

Lemma c0 n : choose n O=1.
Proof. destruct n; reflexivity. Qed.

Lemma absent n k : (n<k)%nat -> choose n k = 0.
Proof.
  revert k; induction n; intros [|k] h; try lia; [reflexivity|].
  change (choose n k + choose n (S k) = 0). rewrite !IHn by lia. ring.
Qed.

Lemma diagonal n : choose n n = 1.
Proof. induction n; [reflexivity|]. change (choose n n+choose n (S n)=1). rewrite IHn, absent by lia. ring. Qed.

Lemma adjacent n k :
  (INR k+1)*choose n (S k) = (INR n - INR k)*choose n k.
Proof.
  revert k. induction n; intros k.
  - destruct k; cbn [choose INR]; ring.
  - rewrite S_INR. destruct k.
    + specialize (IHn O). rewrite !c0 in *. change ((0+1)*(choose n O+choose n 1)=(INR n+1-0)*1).
      change ((0+1)*choose n 1=(INR n-0)*1) in IHn. rewrite c0. lra.
    + pose proof (IHn (S k)) as e. specialize (IHn k).
      rewrite S_INR in e. rewrite S_INR.
      change ((INR k+1+1)*(choose n (S k) + choose n (S (S k))) =
              (INR n+1-(INR k+1))*(choose n k + choose n (S k))).
      nra.
Qed.

Lemma column n f : sumTo n (fun r => countRF r f)=choose n f.
Proof.
  induction n; [destruct f;reflexivity|].
  cbn [sumTo]. rewrite IHn. destruct f.
  - rewrite !c0. cbn [countRF]. ring.
  - cbn [countRF choose]. ring.
Qed.

Lemma add_sum n f g : sumTo n (fun r=>f r+g r) = sumTo n f + sumTo n g.
Proof. induction n; cbn [sumTo]; [ring|rewrite IHn;ring]. Qed.

Lemma row n : sumTo n (fun k => choose n k) = 2^n.
Proof.
  induction n; [reflexivity|].
  rewrite shift, c0.
  assert (pair : sumTo n (fun k => choose (S n) (S k)) =
    sumTo n (fun k => choose n k) + sumTo n (fun k => choose n (S k))).
  { apply (add_sum n (fun k=>choose n k) (fun k=>choose n (S k))). }
  assert (q : sumTo (S n) (fun k => choose n k) = 2^n).
  { cbn [sumTo]. rewrite IHn, absent by lia. ring. }
  rewrite shift, c0 in q. rewrite pair,IHn. cbn [pow]. lra.
Qed.

Lemma cells r : sumTo r (fun f => countRF r f)=size r.
Proof.
  destruct r; [reflexivity|]. rewrite shift. cbn [countRF size]. rewrite row. ring.
Qed.

Definition per (M:Clock) : Rates := fun n r =>
  match r with O => M n O O | S k => M n (S k) 1%nat end.

Lemma represent M : table M -> forall n r f, (r<=n)%nat ->
  M n r f = countRF r f * per M n r.
Proof.
  intros ok n r f rn. destruct r as [|r].
  - destruct f as [|f]; cbn [countRF per]; [ring|].
    rewrite (support _ ok n O (S f) rn) by lia. ring.
  - destruct f as [|k].
    + rewrite (support _ ok n (S r) O rn) by lia. cbn [countRF]. ring.
    + cbn [countRF]. induction k as [|k ih].
      * rewrite c0. cbn [per]. ring.
      * destruct (Nat.le_gt_cases (S k) r) as [le|gt].
        -- pose proof (toggle _ ok n (S r) rn (S k) ltac:(lia)) as e.
           rewrite ih, Nat.sub_succ, minus_INR, S_INR in e by lia.
           assert (p : 0 < INR k + 1) by (pose proof (pos_INR k); lra).
           apply Rmult_eq_reg_l with (INR k+1); [|lra].
           rewrite e, <- (Rmult_assoc (INR k+1) (choose r (S k)) _), adjacent. ring.
        -- rewrite (support _ ok n (S r) (S (S k)) rn) by lia. rewrite absent by lia. ring.
Qed.

Lemma diagRF n : countRF n n = 1.
Proof. destruct n; [reflexivity|apply diagonal]. Qed.

Lemma top n (v:nat->R) : sumTo n (fun r=>countRF r n*v r)=v n.
Proof.
  destruct n; [cbn [sumTo countRF];ring|].
  assert (above : sumTo n (fun r=>countRF r (S n)*v r)=0).
  { assert (e : forall k, (k<=n)%nat ->
       sumTo k (fun r=>countRF r (S n)*v r) = 0).
    { induction k; intros hk; cbn [sumTo countRF]; [ring|].
      rewrite IHk by lia. rewrite absent by lia. ring. }
    apply e; lia. }
  cbn [sumTo]. rewrite above, diagRF. ring.
Qed.

Lemma triangular n v c :
 (forall f, (f<=n)%nat -> sumTo n (fun r=>countRF r f * v r)=choose n f*c) ->
 forall r, (r<=n)%nat -> v r = c.
Proof.
  induction n; intros eq r rn.
  - specialize (eq O ltac:(lia)). rewrite top, diagonal in eq. replace r with O by lia. lra.
  - pose proof (eq (S n) ltac:(lia)) as e. rewrite top, diagonal in e.
    destruct (Nat.eq_dec r (S n)) as [->|ne]; [lra|].
    apply IHn; [|lia]. intros f fn. specialize (eq f ltac:(lia)).
    cbn [sumTo] in eq. replace (v (S n)) with c in eq by lra.
    destruct f; cbn [countRF choose] in eq; [rewrite c0|]; lra.
Qed.

Lemma derive M : table M -> legal (per M).
Proof.
  intro ok. split; [exact (start _ ok)|]. split.
  - intros n r rn. destruct r; apply (nn _ ok); assumption.
  - intros n r rn.
    assert (z : per M n r - per M (S n) r = per M (S n) (S n)).
    { apply (triangular n (fun i => per M n i - per M (S n) i)); [|exact rn].
      intros f fn.
      pose proof (flow _ ok n f fn) as cut.
      rewrite (represent _ ok (S n) (S n) (S f) ltac:(lia)) in cut.
      cbn [countRF] in cut. rewrite cut.
      apply sum_eq. intros i il.
      rewrite (represent _ ok n i f il), (represent _ ok (S n) i f ltac:(lia)). ring. }
    lra.
Qed.

Lemma total_size n : sumTo n size = 2^n.
Proof.
  induction n; [reflexivity|]. change (sumTo n size + 2^n = 2 * 2^n).
  rewrite IHn. ring.
Qed.

Lemma all_mass w : legal w -> forall n, heldMass w n n = 1.
Proof.
  intros [first [nonneg step]] n. induction n.
  - unfold heldMass. cbn [sumTo size]. rewrite first. ring.
  - unfold heldMass in *.
    assert (e : sumTo n (fun r=>size r * w n r) =
      sumTo n (fun r=>size r * w (S n) r) + sumTo n (fun r=>size r * w (S n) (S n))).
    { rewrite <-add_sum. apply sum_eq. intros r rn. rewrite (step n r rn). ring. }
    rewrite scale_sum, total_size in e. cbn [sumTo size]. lra.
Qed.

Lemma drop w : legal w -> forall n h, (n<=h)%nat -> exists d, 0<=d /\
  forall r, (r<=n)%nat -> w h r = w n r - d.
Proof.
  intros [_ [nonneg step]] n h nh. induction nh as [|h nh ih].
  - exists 0. split; [lra|intros;ring].
  - destruct ih as [d [pos equal]]. exists (d+w (S h) (S h)). split.
    + specialize (nonneg (S h) (S h) ltac:(lia)); lra.
    + intros r rn. specialize (equal r rn). specialize (step h r ltac:(lia)); lra.
Qed.

Theorem before_law : BeforeLaw.
Proof.
  intros w law n h nh r rn f. unfold leN in nh,rn.
  destruct (drop w law n h nh) as [d [_ same]].
  assert (e : 1-heldMass w n h=2^n*d).
  { rewrite <-(all_mass w law n). unfold heldMass. rewrite <-sum_minus.
    rewrite <-total_size, <-scale_sum. apply sum_eq. intros i le. rewrite (same i le). ring. }
  unfold eqR,cellMass,plusR,productR,subtract,unitMass,quotient,masks.
  rewrite (same r rn),e. field. apply pow_nonzero. lra.
Qed.

Lemma reduction M : table M -> forall n h, (n<=h)%nat ->
  Depart M n h = 1-heldMass (per M) n h.
Proof.
  intros ok n h nh. unfold Depart, subtract, unitMass, heldMass. f_equal.
  apply sum_eq. intros r rn. rewrite <- cells, <-scale_sum.
  apply sum_eq. intros f _. apply represent; auto;lia.
Qed.

Theorem table_law : TableLaw.
Proof.
  intros c ok n h nh pos r rn f. unfold leN in nh,rn. unfold positiveR in pos.
  pose proof (before_law (per c) (derive c ok) n h nh r rn f) as e.
  unfold eqR,cellMass,plusR,productR,subtract,unitMass,quotient,masks in e.
  rewrite <- (reduction c ok n h nh) in e.
  unfold eqR, quotient,subtract,masks.
  rewrite (represent _ ok n r f rn), (represent _ ok h r f ltac:(lia)).
  apply Rmult_eq_reg_r with (Depart c n h); [|lra].
  unfold Rdiv at 1. rewrite Rmult_assoc, Rinv_l by lra. lra.
Qed.

Lemma withdraw w v n h : past w v n -> (n<=h)%nat ->
  exists d, 0<=d /\ (forall j, (j<=n)%nat -> d <= w n j) /\ v h O = w n O - d.
Proof.
  intros [lv same] nh. destruct (drop _ lv n h nh) as [d [nonneg eq]].
  exists d. split; [assumption|]. split.
  - intros j jn. specialize (eq j jn).
    rewrite (same n (Nat.le_refl _) j jn) in eq.
    pose proof (proj1 (proj2 lv) h j ltac:(lia)). lra.
  - rewrite (eq O ltac:(lia)), (same n (Nat.le_refl _) O ltac:(lia)). reflexivity.
Qed.

Definition once (w:Rates) (n:nat) (d:R) : Rates := fun t r =>
 if Nat.leb t n then w t r else
 if Nat.leb r n then w n r - d else if Nat.eqb r (S n) then d else 0.

Lemma extend w n d : legal w -> 0<=d -> (forall r, (r<=n)%nat -> d<=w n r) ->
 past w (once w n d) n /\ once w n d (S n) O = w n O-d.
Proof.
  intros [first [nonneg step]] low hi. unfold past, legal, once.
  repeat split.
  - exact first.
  - intros t r rt. destruct (Nat.leb_spec0 t n); [apply nonneg;assumption|].
    destruct (Nat.leb_spec0 r n) as [l|l]; [specialize (hi r l); lra|].
    destruct (Nat.eqb r (S n)); lra.
  - intros t r rt. destruct (Nat.leb_spec0 t n) as [l|l];
    destruct (Nat.leb_spec0 (S t) n) as [lt|lt].
    + apply step;assumption.
    + assert (e:t=n) by lia. subst t.
      destruct (Nat.leb_spec0 r n); [|lia].
      destruct (Nat.leb_spec0 (S n) n); [lia|]. rewrite Nat.eqb_refl. ring.
    + lia.
    + destruct (Nat.leb_spec0 (S t) n); [lia|].
      destruct (Nat.eqb_spec (S t) (S n)); [lia|ring].
  - intros t tn r rt. destruct (Nat.leb_spec0 t n); [reflexivity|lia].
  - destruct (Nat.leb_spec0 (S n) n); [lia|reflexivity].
Qed.

Theorem range_law : RangeLaw.
Proof.
  intros w legalW n y. unfold iffP, Next, someW, both, eqR, nextN, zero, leR, allN, implies, leN, subtract.
  split.
  - intros [v [pastV val]]. destruct (withdraw w v n (S n) pastV ltac:(lia)) as [d [nonneg [hi eq]]].
    split; [lra|intros j l; specialize (hi j l); lra].
  - intros [b hi]. destruct (extend w n (w n O-y) legalW ltac:(lra) hi) as [p val].
    exists (once w n (w n O-y)). split; [exact p|lra].
Qed.

Lemma light w n : exists j, (j<=n)%nat /\ forall r, (r<=n)%nat -> w j <= w r.
Proof.
  induction n as [|n [j [jn lo]]].
  - exists O. split; [lia|intros r rn; replace r with O by lia; lra].
  - destruct (Rle_dec (w j) (w (S n))) as [le|gt].
    + exists j. split; [lia|]. intros r rn.
      destruct (Nat.eq_dec r (S n)); [subst;assumption|apply lo;lia].
    + exists (S n). split; [lia|]. intros r rn.
      destruct (Nat.eq_dec r (S n)); [subst;lra|specialize (lo r ltac:(lia));lra].
Qed.

Theorem quiet_law : QuietLaw.
Proof.
  intros w legalW n x. unfold iffP, Always, allW, implies, leN, leR, zero, allN, someN, both, plusR.
  split.
  - intro guaranteed. destruct (light (w n) n) as [j [jn low]].
    destruct (extend w n (w n j) legalW (proj1 (proj2 legalW) n j jn) low) as [p val].
    specialize (guaranteed _ p (S n) ltac:(lia)). exists j. split; [assumption|lra].
  - intros [j [jn cert]] v p h nh.
    destruct (withdraw _ _ _ _ p nh) as [d [_ [hi e]]].
    specialize (hi j jn). lra.
Qed.

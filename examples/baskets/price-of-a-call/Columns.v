From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.

Definition anyN (p:nat->Prop) := exists x,p x.
Definition col (f:Panel) i : Seen := fun t=> f t i.
Fixpoint paid n (q:Seen) :=
  match n with 0 => 0 | S k => paid k (tail q) + if q 0 then 1 else 0 end.
Fixpoint box n (q v s:Seen) :=
  match n with
  | 0 => 1
  | S k => if q 0 && negb (Bool.eqb (v 0) (s 0)) then 0 else box k (tail q) (tail v) (tail s)
  end.
Definition cost n q i := paid n (col q i).
Definition bucket n f q i := box n (col q i) (col f i).
Fixpoint total n q a r :=
  match r with 0=>0 | S k=>total n q a k + cost n q (a+k) end.
Fixpoint extent n f q a r :=
  match r with 0=>0 | S k=>extent n f q a k + mass n (bucket n f q (a+k)) end.
Fixpoint loadAt n f q a r s :=
  match r with 0=>0 | S k=>loadAt n f q a k s + bucket n f q (a+k) s end.

Definition Diverge : nat -> Panel -> Panel -> nat -> nat -> Prop :=
fun n f q i j => anyN (fun t => both (ltN t n)
  (both (eqB (q t i) lit) (both (eqB (q t j) lit) (deny (eqB (f t i) (f t j))))))
.

Definition Apart : nat -> Panel -> Panel -> nat -> nat -> nat -> Prop :=
fun n f q a r p => allN (fun i => implies (ltN i r)
  (both (Diverge n f q (addN a i) p)
    (allN (fun j => implies (ltN j r) (implies (neN i j)
      (Diverge n f q (addN a i) (addN a j)))))))
.

Definition VolumeLaw : Prop :=
allN (fun n => allSeen (fun q => allSeen (fun v =>
  eqN (times (power (paid n q)) (mass n (box n q v))) (power n))))
.

Definition PackingLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun a =>
  allN (fun r => allN (fun p => implies (Apart n f q a r p)
    (leN (addN (extent n f q a r) (mass n (bucket n f q p))) (power n))))))))
.

Definition ChargeLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun a =>
  allN (fun r => allN (fun p => allN (fun h => implies (Apart n f q a r p)
    (leN (times (successor h) r) (addN (total n q a r) (power h))))))))))
.

Definition BonusLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun a =>
  allN (fun r => allN (fun p => allN (fun h => allN (fun k =>
    implies (Apart n f q a r p) (implies (leN (cost n q p) k) (implies (leN k h)
      (leN (addN (times (successor h) r) (power (subN h k)))
        (addN (total n q a r) (power h)))))))))))))
.

Theorem volume_law : VolumeLaw.
Proof.
  intro n. change (forall q v,power (paid n q)*mass n (box n q v)=power n).
  induction n as [|n ih];intros q v. reflexivity.
  assert (branch : forall b, mass n (fun s=>box (S n) q v (lead b s)) =
     if q 0 && negb (Bool.eqb (v 0) b) then 0 else mass n (box n (tail q) (tail v))).
  { intro b.
    change (mass n (fun s=>if q 0 && negb (Bool.eqb (v 0) b)
      then 0 else box n (tail q) (tail v) s)= if q 0 && negb (Bool.eqb (v 0) b) then 0 else mass n (box n (tail q) (tail v))).
    destruct (q 0 && negb (Bool.eqb (v 0) b)).
    - rewrite constant_mass. lia.
    - reflexivity. }
  specialize (ih (tail q) (tail v)).
  change (power (paid n (tail q)+(if q 0 then 1 else 0)) *
     (mass n (fun s=>box (S n) q v (lead false s))+
      mass n (fun s=>box (S n) q v (lead true s)))=power (S n)).
  rewrite !branch. unfold power in *.
  rewrite Nat.pow_succ_r by lia. destruct (q 0),(v 0);cbn [andb negb Bool.eqb];
    rewrite Nat.pow_add_r;cbn [Nat.pow];nia.
Qed.

Lemma disjoint n (q v q' v' s:Seen) t (lt:t<n) (x:q t=true) (y:q' t=true)
    (d:v t<>v' t):box n q v s=0 \/ box n q' v' s=0.
Proof.
  revert q v q' v' s t lt x y d. induction n as [|n ih];intros q v q' v' s t lt x y d. lia.
  cbn [box]. destruct t as [|t].
  - rewrite x,y. destruct (v 0),(v' 0),(s 0);cbn;intuition congruence.
  - pose proof (ih (tail q) (tail v) (tail q') (tail v') (tail s) t ltac:(lia) x y d).
    destruct (q 0 && negb (Bool.eqb (v 0)(s 0))),(q' 0 && negb (Bool.eqb (v' 0)(s 0)));auto.
Qed.
Lemma packed n f q a r p (h:Apart n f q a r p) s :
    loadAt n f q a r s + bucket n f q p s <= 1.
Proof.
  revert p h. induction r as [|r ih];intros p h.
  - assert (lim : forall k m v u, box k m v u<=1).
    { induction k as [|k ih];intros m v u. reflexivity. cbn [box].
      destruct (m 0 && negb (Bool.eqb (v 0)(u 0)));[lia|apply ih]. }
    apply lim.
  - assert (prev:Apart n f q a r p).
    { intros i x. specialize (h i (Nat.lt_lt_succ_r _ _ x)).
      split. exact (proj1 h). intros j y. apply (proj2 h j). unfold ltN in *. lia. }
    assert (head:Apart n f q a r (a+r)).
    { intros i x. split.
      - exact (proj2 (h i (Nat.lt_lt_succ_r _ _ x)) r (Nat.lt_succ_diag_r _) (Nat.lt_neq _ _ x)).
      - exact (proj2 (prev i x)). }
    destruct (proj1 (h r (Nat.lt_succ_diag_r _))) as [t [l [x [y d]]]].
    assert (e : bucket n f q (a+r) s=0 \/ bucket n f q p s=0) by
      exact (disjoint n _ _ _ _ s t l x y d).
    pose proof (ih _ prev). pose proof (ih _ head). cbn [loadAt]. lia.
Qed.
Theorem packing_law : PackingLaw.
Proof.
  intros n f q a r p h.
  assert (massEq: mass n (loadAt n f q a r) = extent n f q a r).
  { clear h. induction r as [|r ih].
    - change (mass n (fun _=>0)=0). rewrite constant_mass. lia.
    - change (mass n (fun s=>loadAt n f q a r s + bucket n f q (a+r) s)=extent n f q a (S r)).
      rewrite mass_add,ih. reflexivity. }
  pose proof (mass_ge n (fun s=>loadAt n f q a r s + bucket n f q p s)
    (fun _=>1) (packed n f q a r p h))as le.
  rewrite mass_add,massEq,constant_mass,Nat.mul_1_r in le. exact le.
Qed.

Lemma scale n h k q v (c:paid n q<=k) (l:k<=h) :
    power n * power (h-k)<=power h * mass n (box n q v).
Proof.
  assert (e:power (paid n q)*mass n (box n q v)=power n)by exact (volume_law n q v).
  rewrite <-e. unfold power.
  replace (2^paid n q * mass n (box n q v)*2^(h-k))
    with ((2^paid n q*2^(h-k))*mass n (box n q v))by nia.
  rewrite <-Nat.pow_add_r. apply Nat.mul_le_mono_r. apply Nat.pow_le_mono_r;lia.
Qed.
Lemma coin n h (v q:Seen):
    power n*(h+1) <= power n*paid n q + power h*mass n (box n q v).
Proof.
  destruct (le_dec (paid n q) h)as [le|le].
  - assert (growth:forall i,i+1<=power i).
    { unfold power. induction i. cbn. lia. rewrite Nat.pow_succ_r by lia. lia. }
    pose proof (scale n h (paid n q) q v (Nat.le_refl _) le).
    pose proof (growth (h-paid n q)). nia.
  - nia.
Qed.
Lemma budget n r a h f q :
    power n*((h+1)*r)<=power n*total n q a r + power h*extent n f q a r.
Proof.
  induction r as [|r ih]. cbn [total extent]. nia.
  pose proof (coin n h (col f (a+r)) (col q (a+r))).
  cbn [total extent]. unfold cost,bucket in *. nia.
Qed.
Lemma use_bonus n r a h p credit f q (ok:Apart n f q a r p)
    (le:power n*credit <= power h*mass n (bucket n f q p)) :
    (h+1)*r + credit <= total n q a r + power h.
Proof.
  assert (cap:extent n f q a r + mass n (bucket n f q p)<=power n)by exact(packing_law n f q a r p ok).
  pose proof (budget n r a h f q).
  assert (pos : 0<power n)by (unfold power;pose proof (Nat.pow_nonzero 2 n ltac:(lia));lia).
  apply (proj2 (Nat.mul_le_mono_pos_l _ _ _ pos)). nia.
Qed.

Theorem charge_law : ChargeLaw.
Proof. intros n f q a r p h ok. pose proof (use_bonus n r a h p 0 f q ok ltac:(lia))as le.
  rewrite Nat.add_0_r,Nat.add_1_r in le. exact le. Qed.
Theorem bonus_law : BonusLaw.
Proof. intros n f q a r p h k ok c bound.
  pose proof (use_bonus n r a h p (power (h-k)) f q ok (scale n h k (col q p) (col f p) c bound))as le.
  rewrite Nat.add_1_r in le. exact le.
Qed.

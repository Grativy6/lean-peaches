From Stdlib Require Import Reals Psatz List Bool.
Require Import SliceBounds SliceDecay SlicePeak.
Open Scope R_scope.

Definition allR (p : R -> Prop) := forall x, p x.
Definition allSend (p : (R -> bool) -> Prop) := forall s, p s.
Definition both (p q : Prop) := p /\ q.
Definition iffP (p q : Prop) := p <-> q.
Definition implies (p q : Prop) := p -> q.
Definition deny (p : Prop) := ~p.
Definition leR (a b : R) := a <= b.
Definition ltR (a b : R) := a < b.
Definition eqR (a b : R) := a = b.
Definition eqB (a b : bool) := a=b.
Definition zero := 0.
Definition one := 1.
Definition ref := 26.
Definition limit := cut.
Definition valid a := 0<=a /\ a<=50.
Definition strict r a := valid a /\ a<>cut r.
Definition lower60 r a := Lower r a slow fast.
Definition lower150 r a := Lower r a fast slow.
Definition tied := Tied.
Inductive Answer := Sixty | Tie | OneFifty.
Definition correct r a t :=
  match t with Sixty => lower60 r a | Tie => tied r a | OneFifty => lower150 r a end.
Definition works r (send : R -> bool) :=
  exists read : bool -> Answer, forall a, strict r a -> correct r a (read (send a)).
Definition heavy a := if Rlt_dec 25 a then true else false.
Definition winner r a := if Rlt_dec a (cut r) then Sixty
                         else if Req_EM_T a (cut r) then Tie else OneFifty.
Definition three r :=
  (forall a, valid a -> correct r a (winner r a)) /\
  ~(exists (send:R -> bool) (read:bool -> Answer), forall a, valid a -> correct r a (read (send a))).
Definition boundedCut r :=
  2630476743 < 100000000 * cut r /\ 100000000 * cut r < 2630476744.
Definition guard r u a := valid a /\ (a<=cut r-u \/ cut r+u<=a).
Definition meter r (allowed : R -> Prop) eps :=
  exists read : R -> Answer, forall a y, allowed a -> Rabs (a-y) <= eps -> correct r a (read y).
Definition inventory := length slow=120%nat /\ length fast=244%nat.

Definition CountLaw : Prop :=
inventory
.

Definition BracketLaw : Prop :=
allR (fun r => implies (tick r) (boundedCut r))
.

Definition PeakLaw : Prop :=
allR (fun r => implies (tick r) (allR (fun a => implies (valid a)
  (both (iffP (lower60 r a) (ltR a (limit r)))
    (both (iffP (tied r a) (eqR a (limit r)))
          (iffP (lower150 r a) (ltR (limit r) a)))))))
.

Definition BitLaw : Prop :=
allR (fun r => implies (tick r) (allSend (fun send =>
  iffP (works r send) (allR (fun a => implies (strict r a)
    (iffP (eqB (send a) (send ref)) (ltR a (limit r))))))))
.

Definition HeavyLaw : Prop :=
allR (fun r => implies (tick r) (deny (works r heavy)))
.

Definition TieLaw : Prop :=
allR (fun r => implies (tick r) (three r))
.

Definition GuardLaw : Prop :=
allR (fun r => implies (tick r) (allR (fun u => allR (fun eps =>
  implies (ltR zero u) (implies (leR u one) (implies (leR zero eps)
    (iffP (meter r (guard r u) eps) (ltR eps u))))))))
.

Definition NoiseLaw : Prop :=
allR (fun r => implies (tick r) (allR (fun eps => implies (leR zero eps)
  (iffP (meter r (strict r) eps) (eqR eps zero)))))
.

Theorem count_law : CountLaw.
Proof. vm_compute. split; reflexivity. Qed.

Local Opaque slow fast cut heat value weight.

Theorem bracket_law : BracketLaw.
Proof. exact cut_bounds. Qed.

Theorem peak_law : PeakLaw.
Proof.
  intros r t a [lo hi]. exact (who r t a lo hi).
Qed.

Lemma sixty r (t:tick r) a (v:valid a) (ans:Answer) :
    correct r a ans -> (ans=Sixty <-> a<cut r).
Proof.
  destruct (who r t a (proj1 v) (proj2 v)) as [l [tie g]].
  destruct ans; cbn [correct]; unfold lower60, lower150, tied;
    intro ok; split; try reflexivity; try discriminate; intro h;
      first [apply l in ok|apply tie in ok|apply g in ok]; try lra; exfalso; lra.
Qed.

Lemma left_ok r (t:tick r) a (v:valid a) :
   a<cut r -> correct r a Sixty.
Proof. exact (proj2 (proj1 (who r t a (proj1 v) (proj2 v)))). Qed.
Lemma right_ok r (t:tick r) a (v:valid a) :
   cut r<a -> correct r a OneFifty.
Proof. exact (proj2 (proj2 (proj2 (who r t a (proj1 v) (proj2 v))))). Qed.

Theorem bit_law : BitLaw.
Proof.
  intros r t send. destruct (inside r t) as [lc rc]. split.
  - intros [read ok].
    assert (low : strict r 26) by (unfold strict,valid; lra).
    assert (high : strict r 27) by (unfold strict,valid; lra).
    assert (l : read (send 26)=Sixty).
    { exact (proj2 (sixty _ t _ (proj1 low) _ (ok 26 low)) lc). }
    assert (g : read (send 27)<>Sixty).
    { intro bad. pose proof (proj1 (sixty _ t _ (proj1 high) _ (ok 27 high)) bad). lra. }
    intros a va. unfold iffP, eqB, ltR, limit, ref.
    rewrite <- (sixty _ t _ (proj1 va) _ (ok a va)).
    split; [intros ->;assumption|]. intro h.
    destruct (send a), (send 26), (send 27); congruence.
  - intro split'. exists (fun b => if Bool.eqb b (send 26) then Sixty else OneFifty).
    intros a va. pose proof (split' a va) as good. unfold iffP, eqB, ltR, limit, ref in good.
    destruct (Bool.eqb (send a) (send 26)) eqn:eq.
    + rewrite Bool.eqb_true_iff in eq. apply (left_ok _ t _ (proj1 va)). now apply good.
    + apply (right_ok _ t _ (proj1 va)).
      destruct va as [_ ne]. destruct (Rtotal_order a (cut r)) as [lt|[equal|gt]].
      * apply good in lt. rewrite lt,Bool.eqb_reflx in eq. discriminate.
      * contradiction.
      * assumption.
Qed.

Theorem heavy_law : HeavyLaw.
Proof.
  intros r t ok. destruct (inside _ t) as [low high].
  assert (strict27 : strict r 27) by (unfold strict,valid; lra).
  pose proof (proj1 (proj1 (bit_law r t heavy) ok 27 strict27)) as bad.
  assert (eq : eqB (heavy 27) (heavy ref)).
  { unfold eqB,heavy,ref. destruct (Rlt_dec 25 27),(Rlt_dec 25 26); [reflexivity|lra|lra|lra]. }
  specialize (bad eq). unfold ltR,limit in bad. lra.
Qed.

Lemma answer_correct r (t:tick r) a (v:valid a) ans :
  correct r a ans <-> ans=winner r a.
Proof.
  destruct (who _ t _ (proj1 v) (proj2 v)) as [l [tie g]].
  unfold winner. destruct (Rlt_dec a (cut r)),(Req_EM_T a (cut r)); destruct ans;
    cbn [correct]; unfold lower60,lower150,tied; rewrite ?l,?tie,?g;
      split; intros; try discriminate; try reflexivity; try lra; exfalso; lra.
Qed.

Theorem tie_law : TieLaw.
Proof.
  intros r t. split.
  - intros a va. now apply (answer_correct _ t _ va).
  - intros [send [read ok]]. destruct (inside _ t) as [low high].
    assert (l : read (send 26) = Sixty).
    { pose proof (proj1 (answer_correct _ t 26 ltac:(unfold valid;lra) _)
        (ok 26 ltac:(unfold valid;lra))) as h. unfold winner in h.
      destruct (Rlt_dec 26 (cut r)); [assumption|lra]. }
    assert (mid : read (send (cut r))=Tie).
    { pose proof (proj1 (answer_correct _ t (cut r) ltac:(unfold valid;lra) _)
        (ok (cut r) ltac:(unfold valid;lra))) as h. unfold winner in h.
      destruct (Rlt_dec (cut r) (cut r)),(Req_EM_T (cut r) (cut r)); try lra; assumption. }
    assert (g : read (send 27)=OneFifty).
    { pose proof (proj1 (answer_correct _ t 27 ltac:(unfold valid;lra) _)
        (ok 27 ltac:(unfold valid;lra))) as h. unfold winner in h.
      destruct (Rlt_dec 27 (cut r)),(Req_EM_T 27 (cut r)); try lra; assumption. }
    destruct (send 26), (send (cut r)), (send 27); congruence.
Qed.

Lemma band a y eps : Rabs (a-y) <= eps <-> -eps<=a-y<=eps.
Proof.
  split; [|apply Rabs_le]. intro near. pose proof (Rle_abs (a-y)).
  pose proof (Rle_abs (-(a-y))) as other. rewrite Rabs_Ropp in other. lra.
Qed.

Theorem guard_law : GuardLaw.
Proof.
  intros r t u eps hp hs he. unfold ltR,zero,one,leR in *.
  destruct (inside r t) as [lo hi]. split.
  - intros [read ok]. unfold ltR.
    apply Rnot_le_lt. intro overlap.
    assert (left : guard r u (cut r-u)) by (unfold guard,valid; lra).
    assert (right : guard r u (cut r+u)) by (unfold guard,valid; lra).
    assert (a : correct r (cut r-u) (read (cut r))).
    { apply ok; [assumption|apply Rabs_le; lra]. }
    assert (b : correct r (cut r+u) (read (cut r))).
    { apply ok; [assumption|apply Rabs_le; lra]. }
    pose proof (proj2 (sixty r t _ (proj1 left) _ a) ltac:(lra)) as decided.
    pose proof (proj1 (sixty r t _ (proj1 right) _ b) decided). lra.
  - intro room. unfold ltR in room.
    exists (fun y => if Rlt_dec y (cut r) then Sixty else OneFifty).
    intros a y [valid_a domain] near. apply band in near.
    destruct (Rlt_dec y (cut r)).
    + apply (left_ok _ t _ valid_a). lra.
    + apply (right_ok _ t _ valid_a). lra.
Qed.

Theorem noise_law : NoiseLaw.
Proof.
  intros r t eps he. unfold leR,zero in he. split.
  - intros [read ok]. unfold eqR,zero.
    destruct (Req_dec eps 0) as [same|nz]; [assumption|].
    set (u := Rmin eps 1).
    assert (small : u<=1) by apply Rmin_r.
    assert (fits : u<=eps) by apply Rmin_l.
    assert (pos : 0<u) by (unfold u,Rmin; destruct (Rle_dec eps 1); lra).
    assert (restricted : meter r (guard r u) eps).
    { exists read. intros a y [live gap] near. apply ok; [split; [assumption|lra]|assumption]. }
    pose proof (proj1 (guard_law r t u eps pos small he) restricted) as bad.
    unfold ltR in bad. lra.
  - intro eq. unfold eqR,zero in eq. subst eps. exists (winner r).
    intros a y [va _] accurate. apply band in accurate.
    replace y with a by lra. now apply (answer_correct _ t _ va).
Qed.

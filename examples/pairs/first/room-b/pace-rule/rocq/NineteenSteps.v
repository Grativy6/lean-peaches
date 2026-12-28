From Stdlib Require Import Reals Psatz FunctionalExtensionality.
Require AfterTheVote.
Module F := AfterTheVote.

Definition leN (a b : nat) := a <= b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition zero := 0.
Open Scope R_scope.
Definition Scalar := R.
Definition allR (p:Scalar -> Prop) := forall x,p x.
Definition someR (p:Scalar -> Prop) := exists x,p x.
Definition eqR (x y:R) := x=y.
Definition leR (x y:R) := x<=y.
Definition ltR (x y:R) := x<y.
Definition Rates := F.Rates.
Definition allW (p:Rates->Prop) := forall w,p w.
Definition someW (p:Rates->Prop) := exists w,p w.
Definition r1:=1.
Definition r0:=0.
Definition twice (x:R) := 2*x.
Definition complement (x:R) := 1-x.
Definition Face := nat->nat->R.
Definition see (w:Rates) j : Face :=
 fun r f => if Nat.leb r j then F.cellMass w j r f else 0.
Definition tip (a:Face) t := 0<a t 1%nat /\ forall i, 0<a i 1%nat -> (i<=t)%nat.
Definition newDate (old now:Face) := exists j,0<now j 1%nat /\ old j 1%nat=0.
Definition registers (a:Face) t := forall r f, 0<a r f -> (0<f<t)%nat ->
   (f*(t+1)<>(f+1)*r)%nat.
Definition fire old now := newDate old now /\ exists t, tip now t /\ registers now t.
Definition followsRule (x:R) (w:Rates) :=
 F.legal w /\ w 1%nat 1%nat=x /\
 (forall j, (1<=j<16)%nat -> w (S j) (S j)=see w j 1%nat 1%nat/2) /\
 (forall j,(16<=j)%nat ->
 let decide:=fire (see w 16%nat) (see w j) in
 (decide -> w (S j) (S j)=see w j 1%nat 1%nat) /\
 (~decide -> w (S j) (S j)=see w j 1%nat 1%nat/2)).
Definition hit (w:Rates) h :=
 0<w h h /\ forall j,(h<=j)%nat -> w (S j) (S j)=0.

Definition Input : Scalar -> Prop :=
fun x => both (ltR r0 x) (leR (twice x) r1)
.

Definition Quiet : Rates -> nat -> Scalar -> Prop :=
fun w h q => allN (fun j => implies (leN h j) (eqR (w j zero) q))
.

Definition StartLaw : Prop :=
allR (fun x => implies (Input x) (someW (fun w => followsRule x w)))
.

Definition StopLaw : Prop :=
allR (fun x => implies (Input x) (allW (fun w => implies (followsRule x w)
  (both (hit w 19) (Quiet w 19 (complement (twice x)))))))
.

Definition FreedomLaw : Prop :=
allR (fun q => implies (leR r0 q) (implies (ltR q r1) (someR (fun x =>
  someW (fun w => both (Input x) (both (followsRule x w) (both (hit w 19) (Quiet w 19 q))))))))
.

Definition UniqueLaw : Prop :=
allR (fun x => allW (fun w => allW (fun v =>
 implies (followsRule x w) (implies (followsRule x v)
 (allN (fun j => allN (fun r => implies (leN r j)
   (eqR (w j r) (v j r)))))))))
.

Lemma seen_one w j r : (1<=r<=j)%nat -> see w j r 1%nat=w j r.
Proof.
  intros lim. unfold see,F.cellMass. destruct (Nat.leb_spec0 r j); [|lia].
  destruct r; [lia|]. cbn [F.countRF]. rewrite F.c0. ring.
Qed.
Lemma outside w j r f : (j<r)%nat -> see w j r f=0.
Proof. intro less. unfold see. destruct (Nat.leb_spec0 r j);[lia|reflexivity]. Qed.
(* Equal past implies identical faces, so the next payment is determined. *)
Lemma advance x w v j : followsRule x w -> followsRule x v ->
 (forall i, (i<=j)%nat -> forall r, (r<=i)%nat -> w i r=v i r) ->
 w (S j) (S j)=v (S j) (S j).
Proof.
  intros [_ [a [wa wb]]] [_ [b [va vb]]] same.
  assert (read : forall t, (t<=j)%nat -> see w t=see v t).
  { intros t bound. apply functional_extensionality;intro r. apply functional_extensionality;intro k.
    unfold see,F.cellMass. destruct (Nat.leb_spec0 r t); [rewrite same by lia|];reflexivity. }
  destruct (Nat.eq_dec j 0) as [->|pos]; [congruence|].
  destruct (Nat.lt_ge_cases j 16) as [small|large].
  - rewrite wa, va, read by lia. reflexivity.
  - specialize (wb j large). specialize (vb j large).
    rewrite (read 16%nat large), (read j (Nat.le_refl _)) in wb.
    destruct wb as [a1 a2]. destruct vb as [b1 b2].
    destruct (Req_EM_T (w (S j) (S j)) (v (S j) (S j))) as [eq|diff];[assumption|].
    assert (nf:~fire (see v 16%nat) (see v j)).
    { intros f. specialize (a1 f);specialize (b1 f);lra. }
    specialize (a2 nf);specialize (b2 nf);lra.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros x w v runW runV j.
  assert (p:forall t, (t<=j)%nat -> forall i,(i<=t)%nat -> w t i=v t i).
  { induction j as [|j ih].
    - intros t l i b. replace t with O by lia. replace i with O by lia.
      exact (eq_trans (proj1 (proj1 runW)) (eq_sym (proj1 (proj1 runV)))).
    - intros t lt_ i bound. destruct (Nat.le_gt_cases t j) as [l|l]; [apply ih;lia|].
      replace t with (S j) in * by lia.
      pose proof (advance x w v j runW runV ih) as pay.
      destruct (Nat.eq_dec i (S j)) as [->|ne]; [assumption|].
      pose proof (proj2 (proj2 (proj1 runW)) j i ltac:(lia)).
      pose proof (proj2 (proj2 (proj1 runV)) j i ltac:(lia)).
      specialize (ih j (Nat.le_refl _) i ltac:(lia)). lra. }
  exact (p _ (Nat.le_refl _)).
Qed.

Definition rent (x:R) (n:nat) := 2*x*(/2)^n.
Definition path (x:R) : Rates := fun n r =>
  (if Nat.eqb r O then 1-2*x else 0) +
  (if Nat.leb n 18 then rent x n
   else if Nat.eqb r 19 then rent x 18 else 0).

Lemma next_rent x n : rent x (S n)=rent x n/2.
Proof. unfold rent. cbn [pow]. field. Qed.
Lemma pos x n : 0<x -> 0<rent x n.
Proof.
  intro l. induction n. unfold rent. cbn [pow]. lra.
  rewrite next_rent. lra.
Qed.
Lemma sound x : Input x -> F.legal (path x).
Proof.
  intros [lo hi]. unfold ltR,r0 in lo. unfold leR,r1,twice in hi.
  split.
  - change (1-2*x+2*x*1=1). ring.
  - split.
    + intros n r b. unfold path.
      pose proof (pos x n lo). pose proof (pos x 18 lo).
      destruct (Nat.eqb r O), (Nat.leb n 18), (Nat.eqb r 19);lra.
    + intros n r rn. unfold path.
      destruct (Nat.eqb_spec (S n) O);[lia|].
      destruct (Nat.leb_spec0 n 18), (Nat.leb_spec0 (S n) 18).
      * rewrite next_rent. lra.
      * replace n with 18%nat in * by lia.
        destruct (Nat.eqb_spec r 19); [lia|]. rewrite Nat.eqb_refl. lra.
      * lia.
      * destruct (Nat.eqb_spec (S n) 19);[lia|lra].
Qed.

Lemma row1 x n r : (1<=r<=n)%nat -> (n<=18)%nat ->
 see (path x) n r 1%nat = rent x n.
Proof.
  intros rn b. rewrite seen_one by lia. unfold path.
  destruct (Nat.eqb_spec r O);[lia|]. rewrite (proj2 (Nat.leb_le _ _) b). ring.
Qed.

Lemma dark x j : (19<=j)%nat -> path x (S j) (S j)=0 /\ see (path x) j 1%nat 1%nat=0.
Proof.
  intro l. rewrite seen_one by lia. unfold path.
  destruct (Nat.leb_spec0 j 18); [lia|].
  destruct (Nat.leb_spec0 (S j) 18); [lia|].
  destruct (Nat.eqb_spec (S j) 19); [lia|].
  replace (Nat.eqb (S j) 0) with false by reflexivity.
  change (0+0=0 /\ 0+0=0). split;ring.
Qed.

Lemma wait17 x : 0<x -> ~fire (see (path x) 16%nat) (see (path x) 17%nat).
Proof.
  intros lo [_ [t [[p last] clear]]].
  assert (eq:t=17%nat).
  { assert (small:(t<=17)%nat).
    { destruct (Nat.le_gt_cases t 17); [assumption|].
      rewrite outside in p by lia. lra. }
    assert (here:0<see (path x) 17%nat 17%nat 1%nat)
      by (rewrite row1 by lia;now apply pos).
    specialize (last _ here). lia. }
  subst t. apply (clear 9%nat 1%nat); [rewrite row1 by lia;now apply pos|lia|reflexivity].
Qed.

Lemma clear19 f r : (0<f<18)%nat -> (f*19<>(f+1)*r)%nat.
Proof.
  intros range eq.
  do 18 (destruct f as [|f]; [lia|]). lia.
Qed.

Lemma pay18 x : 0<x -> fire (see (path x) 16%nat) (see (path x) 18%nat).
Proof.
  intro lo. assert (live:0<see (path x) 18%nat 18%nat 1%nat)
    by (rewrite row1 by lia;now apply pos).
  split.
  - exists 18%nat. split; [assumption|apply outside;lia].
  - exists 18%nat. split.
    + split; [assumption|]. intros j p. destruct (Nat.le_gt_cases j 18);[assumption|].
      rewrite outside in p by lia. lra.
    + intros r f _ limits. apply clear19. assumption.
Qed.

Lemma halfpay x j : (1<=j<18)%nat ->
 path x (S j) (S j) = see (path x) j 1%nat 1%nat/2.
Proof.
  intro ok. rewrite row1 by lia. unfold path.
  destruct (Nat.eqb_spec (S j) O); [lia|].
  destruct (Nat.leb_spec0 (S j) 18); [rewrite next_rent;lra|lia].
Qed.

Lemma obey x : Input x -> followsRule x (path x).
Proof.
  intro inp. pose proof (proj1 inp) as lo. unfold ltR,r0 in lo.
  split; [apply sound;assumption|]. split.
  - change (0+rent x 1=x). unfold rent. cbn [pow]. field.
  - split; [intros;apply halfpay;lia|].
    intros j late. cbv zeta.
    destruct (Nat.lt_ge_cases j 18) as [early|on_].
    + split; [|intros;apply halfpay;lia].
      intro fireNow. assert (j=16%nat \/ j=17%nat) by lia.
      destruct H as [->| ->].
      * destruct fireNow as [[i [p z]] _]. lra.
      * contradiction (wait17 _ lo fireNow).
    + destruct (Nat.eq_dec j 18) as [->|gt].
      * split.
        -- intro. rewrite row1 by lia. change (0+rent x 18=rent x 18). ring.
        -- intro nf. exfalso. exact (nf (pay18 _ lo)).
      * destruct (dark x j ltac:(lia)) as [z y]. rewrite z,y. split;intro;lra.
Qed.

Theorem start_law : StartLaw.
Proof. intros x p. exists (path x). now apply obey. Qed.

Theorem stop_law : StopLaw.
Proof.
  intros x p w run. pose proof (unique_law x w (path x) run (obey x p)) as eq.
  unfold allN,implies,leN,eqR in eq.
  split.
  - split.
    + rewrite eq by lia. change (0<0+rent x 18).
      pose proof (pos x 18 (proj1 p)); lra.
    + intros j late. rewrite eq by lia. exact (proj1 (dark x j late)).
  - intros j late. unfold eqR,zero,complement,twice. rewrite eq by lia.
    unfold path. unfold leN in late. destruct (Nat.leb_spec0 j 18); [lia|].
    change (1-2*x+0=1-2*x). ring.
Qed.

Theorem freedom_law : FreedomLaw.
Proof.
  intros q a b. unfold leR,ltR,r0,r1 in *.
  set (x:=(1-q)/2).
  assert (h:Input x) by (unfold Input,both,ltR,leR,r0,r1,twice,x; split;lra).
  exists x,(path x). split;[assumption|]. split;[now apply obey|].
  replace q with (complement (twice x)) by (unfold complement,twice,x;lra).
  exact (stop_law _ h _ (obey x h)).
Qed.

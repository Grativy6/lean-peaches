From Stdlib Require Import Arith Bool Lia List.
Require Import Fault Panels Fixed Persist.
Import ListNotations.
Definition allPanel (p:Panel->Prop) := forall g,p g.
Definition allL (p:list nat->Prop) := forall g,p g.
Definition allN (p:nat->Prop) := forall i,p i.
Definition allB (p:bool->Prop) := forall r,p r.
Definition leN (x y:nat) := x<=y.
Definition ltN (x y:nat) := x<y.
Definition timesN (x y:nat) := x*y.
Definition plusN (x y:nat) := x+y.
Definition both (x y:Prop) := x/\y.
Definition iffP (x y:Prop) := x<->y.
Definition negP (x:Prop) := ~x.
Definition off:=false.
Definition on:=true.
Definition once:=nodup Nat.eq_dec.
Definition three:=[1;2;3].
Definition lastThree:=[0;4;6].
Definition trustedFour:=[1;2;3;4].
Definition empty:list nat:=[].
Definition high:=[138].
Definition separateThree:=[85;86;87].
Definition copiedThree:=[85;85;85].
Definition bothEnds:=[85;138].
Definition donors:=[85;86;87;88;93;94;97;99;102;104;105;109;110;113;114;115;116;117;118;119;120;121;122;124;126;128;130;131;132].
Definition classify i:=if in_dec Nat.eq_dec i donors then 0 else
   if i=?136 then 1 else if i=?138 then 2 else 3.
Definition physical:Panel:=fun i=>block (classify i).
Definition tenReads r s u t e:=distinguishes lamp (target r) ten (once s) (once u) t e.
Definition fourReads s u t e:=distinguishes physical full four (once s) (once u) t e.
Definition fourth (r:bool):=if r then (7,23) else (11,90).
Definition tenTest r s u t e:=
  let a:=apartEnough lamp (once s) (once u) t e in
  a 5 7 /\ a 9 13 /\ a 5 13 /\ a (fst (fourth r)) (snd (fourth r)).
Definition fourTest s u t e:=
  let a:=apartEnough physical (once s) (once u) t e in a 0 1 /\ a 2 3.

Definition SpaceLaw : Prop :=
allPanel (fun g => allN (fun x => allN (fun y => allL (fun u =>
  allN (fun a => allN (fun b => allN (fun e =>
    iffP (overlap g x y u a b e) (leN (apart g x y u) (plusN (plusN a b) e)))))))))
.

Definition TenLaw : Prop :=
allB (fun r => allL (fun s => allL (fun u => allN (fun t => allN (fun e =>
  iffP (tenReads r s u t e) (tenTest r s u t e))))))
.

Definition BlockLaw : Prop :=
allL (fun s => allL (fun u => allN (fun t => allN (fun e =>
  iffP (fourReads s u t e) (fourTest s u t e)))))
.

Definition NameLaw : Prop :=
both (tenReads off three lastThree 1 0) (negP (tenReads on three lastThree 1 0))
.

Definition AnyLaw : Prop :=
allN (fun t => allN (fun e => tenReads on trustedFour empty t e))
.

Definition CopyLaw : Prop :=
both (fourReads high separateThree 1 0) (negP (fourReads high copiedThree 1 0))
.

Definition TwentyNineLaw : Prop :=
allN (fun t => allN (fun e => iffP (fourReads high donors t e)
    (ltN (plusN (timesN 2 t) e) 29)))
.

Definition ForeverLaw : Prop :=
allN (fun t => allN (fun e => fourReads bothEnds empty t e))
.
Theorem space_law : SpaceLaw.
Proof. exact Persist.space. Qed.

Definition included x y i j:=forallb (fun k=>Nat.leb (diff (lamp k i) (lamp k j))
    (diff (lamp k x) (lamp k y))) (seq 0 7).
Definition rows:=[5;7;9;11;13;15;17;19;23;90].
Definition test r x y:= Nat.eqb (target r x) (target r y) ||
   included x y 5 7 || included x y 9 13 || included x y 5 13 ||
   included x y (fst (fourth r)) (snd (fourth r)).
Lemma narrow r:forallb (fun x=>forallb (test r x) rows) rows=true.
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma mem n:ten n->In n rows.
Proof. unfold ten,rows;cbn;intuition congruence. Qed.
Lemma helps x y i j (w:included x y i j=true)
    s u t e (v:apartEnough lamp s u t e i j) : apartEnough lamp s u t e x y.
Proof.
  refine (Persist.lift _ _ _ _ _ _ _ _ _ _ v).
  intro k. destruct (lt_dec k 7).
  - unfold included in w. rewrite forallb_forall in w. apply Nat.leb_le,w,in_seq;lia.
  - replace k with (7+(k-7)) by lia. exact (Nat.le_refl 0).
Qed.
Theorem ten_law : TenLaw.
Proof.
  intros r s u t e. unfold iffP,tenReads,tenTest. rewrite Persist.separate.
  split.
  - intro h. repeat split;apply h;destruct r;unfold ten;cbn [fourth fst snd];try tauto;try discriminate.
  - intros [a [b [c d]]] x y p q ne.
    pose proof (narrow r) as z. rewrite forallb_forall in z.
    specialize (z x (mem _ p)). rewrite forallb_forall in z. specialize (z y (mem _ q)).
    unfold test in z. rewrite !orb_true_iff,Nat.eqb_eq in z.
    destruct z as [[[[f|f]|f]|f]|f];[contradiction| | | |].
    + exact (helps _ _ _ _ f _ _ _ _ a).
    + exact (helps _ _ _ _ f _ _ _ _ b).
    + exact (helps _ _ _ _ f _ _ _ _ c).
    + exact (helps _ _ _ _ f _ _ _ _ d).
Qed.
Lemma move g x y s u t e (h:apartEnough g s u t e x y):apartEnough g s u t e y x.
Proof.
  refine (Persist.lift g _ _ _ _ _ _ _ _ _ h).
  intro i. destruct (g i x),(g i y);apply Nat.le_refl.
Qed.
Lemma leadLow y (h:y=1 \/ y=2) i:diff (physical i 0) (physical i 1)<=diff (physical i 0) (physical i y).
Proof. unfold physical;destruct h as [-> | ->];destruct (classify i) as [|[|[|z]]];cbn;lia. Qed.
Lemma leadHigh x (h:x=1 \/ x=2) i:diff (physical i 2) (physical i 3)<=diff (physical i x) (physical i 3).
Proof. unfold physical;destruct h as [-> | ->];destruct (classify i) as [|[|[|z]]];cbn;lia. Qed.
Theorem block_law : BlockLaw.
Proof.
  intros s u t e. unfold iffP,fourReads,fourTest. rewrite Persist.separate.
  split.
  - intro m. split;apply m;unfold four;try tauto;discriminate.
  - intros [a b] x y p q ne.
    assert (l:forall z,z=1 \/ z=2 -> apartEnough physical (once s) (once u) t e 0 z).
    { intros z h. exact (Persist.lift _ _ _ _ _ (leadLow z h) _ _ _ _ a). }
    assert (g:forall z,z=1 \/ z=2 -> apartEnough physical (once s) (once u) t e z 3).
    { intros z h. exact (Persist.lift _ _ _ _ _ (leadHigh z h) _ _ _ _ b). }
    destruct p as [-> | [-> | [-> | ->]]],q as [-> | [-> | [-> | ->]]];
      first [exfalso;apply ne;reflexivity | apply l;auto | apply g;auto | apply move,l;auto | apply move,g;auto].
Qed.
Theorem name_law : NameLaw.
Proof.
  split.
  - apply (ten_law off three lastThree 1 0). vm_compute;repeat split;auto;lia.
  - intro m. destruct (proj1 (ten_law _ _ _ _ _) m) as [_ [_ [_ d]]].
    vm_compute in d;lia.
Qed.
Theorem any_law : AnyLaw.
Proof.
  intros t e. apply (ten_law on trustedFour empty t e);unfold tenTest;repeat split;left;vm_compute;lia.
Qed.
Theorem copy_law : CopyLaw.
Proof.
  split.
  - apply (block_law high separateThree 1 0). vm_compute;split;lia.
  - intro h. pose proof (proj1 (block_law _ _ _ _) h) as [a _]. vm_compute in a;lia.
Qed.
Theorem twenty_nine_law : TwentyNineLaw.
Proof.
  intros t e. split.
  - intro h. pose proof (proj1 (block_law _ _ _ _) h) as [a _].
    change (0<0 \/ 2*t+e<29) in a;unfold ltN,timesN,plusN;lia.
  - intro h. apply (block_law high donors t e).
    change ((0<0 \/ 2*t+e<29) /\ (0<1 \/ 2*t+e<0)).
    unfold ltN,timesN,plusN in h;lia.
Qed.
Theorem forever_law : ForeverLaw.
Proof.
  intros t e. apply (block_law bothEnds empty t e). split;left;vm_compute;lia.
Qed.

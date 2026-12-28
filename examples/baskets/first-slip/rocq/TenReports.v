From Stdlib Require Import ZArith Lia.
Require Import TenGuard.
Open Scope Z_scope.
Definition tenPow (p : nat) : Zed := 10 ^ Z.of_nat p.
Definition trillion : Zed := 1000000000000.
Definition absI (x : Zed) : Zed := Z.abs x.
Definition divI (n d : Zed) : Zed := n/d.
Definition strictI (a b : Zed) := a < b.
Definition weakI (a b : Zed) := a <= b.
Definition bothI (a b : Prop) := a /\ b.
Definition eqI (a b : Zed) := a = b.
Definition impI (a b : Prop) := a -> b.
Definition intPair (x y : Zed) : XY Zed := (x,y).
Definition readp : XY Zed := (8440447670511,(-866180301128)).
Definition readq : XY Zed := (8442286561037,(-865427474060)).
Definition readr : XY Zed := (8446163200735,(-863841281942)).
Definition reads : XY Zed := (8449531104290,(-862464207746)).
Definition readt : XY Zed := (8451368066375,(-861713483130)).
Definition centerp : XY Zed := (844044767051132,(-86618030112850)).
Definition centerq : XY Zed := (844228656103656,(-86542747405950)).
Definition centerr : XY Zed := (844616320073549,(-86384128194250)).
Definition centers : XY Zed := (844953110428951,(-86246420774550)).
Definition centert : XY Zed := (845136806637538,(-86171348313050)).
Definition twin0 : XY Zed := (844044767051132,(-86618030112852)).
Definition twin1 : XY Zed := (844228656103658,(-86542747405948)).
Definition twin2 : XY Zed := (844616320073552,(-86384128194252)).
Definition twin3 : XY Zed := (844953110428948,(-86246420774548)).
Definition twin4 : XY Zed := (845136806637542,(-86171348313052)).
Definition alternate : XY Zed := (844616320073552,(-86384128194253)).
Definition span : Zed := 8.
Definition stepI : Zed := 16.
Definition tenScale : Zed := 10000000000.
Definition detFull := fullDet Z Z.add Z.mul Z.sub.
Definition cut (p q r s t : XY Zed) := deltaQ Z Z.add Z.mul Z.sub
  (lead Z Z.mul Z.sub p q r s t) (mix Z Z.mul Z.sub p q r s t) (tailQ Z Z.mul Z.sub p q r s t).
Definition major (p q r s t : XY Zed) := minor Z Z.add Z.mul Z.sub
  (diff Z Z.sub p q) (diff Z Z.sub p r) (diff Z Z.sub p s) (diff Z Z.sub p t).
Definition here := conic Z Z.add Z.mul Z.sub.

Definition retained (i : Zed) :=
  13960000 - 497*i.

Definition aRun (i : Zed) :=
  641*13960000 - retained i.

Definition aRise (i : Zed) :=
  148*13960000 + retained i.

Definition bRun (i : Zed) :=
  396*13960000 - retained i.

Definition bRise (i : Zed) :=
  438*13960000 + retained i.

Definition levelA (i : Zed) :=
  308*aRun i - 379*aRise i.

Definition levelB (i : Zed) :=
  874*bRise i + 1078*bRun i.

Definition rawX (i : Zed) :=
  bRun i * levelA i + aRun i * levelB i.

Definition rawY (i : Zed) :=
  bRise i * levelA i - aRise i * levelB i.

Definition den (i : Zed) :=
  2 * (aRun i * bRise i + aRise i * bRun i).

Definition strictRound (a b k : Zed) :=
  strictI (2 * absI (a - k*b)) b.

Definition nearest (a b : Zed) :=
  divI (2*a+b) (2*b).

Definition reference (i : Zed) (c : XY Zed) :=
  bothI (strictRound (trillion * rawX i) (den i) (zx c))
        (strictRound (trillion * rawY i) (den i) (zy c)).

Definition shareAt (s a b x y : Zed) :=
  bothI (strictRound (a*s) b (nearest (a*s) b))
    (bothI (strictRound (x*s) trillion (nearest (a*s) b))
           (strictRound (y*s) trillion (nearest (a*s) b))).

Definition onePoint (s i : Zed) (p q : XY Zed) :=
  bothI (shareAt s (rawX i) (den i) (zx p) (zx q))
        (shareAt s (rawY i) (den i) (zy p) (zy q)).

Definition samePrint (s : Zed) :=
  bothI (onePoint s 58 twin0 twin0) (bothI (onePoint s 1724 twin1 twin1)
  (bothI (onePoint s 5234 twin2 alternate) (bothI (onePoint s 8281 twin3 twin3)
  (onePoint s 9942 twin4 twin4)))).

Definition validFit (p q r s t : XY Zed) :=
  bothI (strictI 0 (absI (major p q r s t))) (bothI (strictI 0 (absI (detFull p q r s t)))
    (bothI (eqI (here p q r s t p) 0) (bothI (eqI (here p q r s t q) 0)
    (bothI (eqI (here p q r s t r) 0) (bothI (eqI (here p q r s t s) 0)
    (eqI (here p q r s t t) 0)))))).

Definition difference (r : XY Zed) :=
  cut twin0 twin1 r twin3 twin4.

Definition ReferenceLaw : Prop :=
  bothI (reference 58 centerp) (bothI (reference 1724 centerq) (bothI (reference 5234 centerr)
    (bothI (reference 8281 centers) (reference 9942 centert)))).

Definition RivalsLaw : Prop :=
  bothI (validFit twin0 twin1 twin2 twin3 twin4)
   (bothI (validFit twin0 twin1 alternate twin3 twin4)
   (bothI (strictI 0 (difference twin2)) (bothI (strictI (difference alternate) 0)
    (bothI (eqI (zx alternate) (zx twin2)) (eqI (zy twin2 - zy alternate) 1))))).

Definition isBound (g f c : Zed) :=
  bothI (weakI (2*g*(c-1)) (2*f-1)) (weakI (2*f+1) (2*g*(c+1))).

Definition reported (g n d f : Zed) :=
  weakI (2 * absI (g*n - f*d)) d.

Definition tenBand (a : Zed) :=
  iv (stepI*a-span) (stepI*a+span).

Definition tenBox (p : XY Zed) :=
  rect (tenBand (zx p)) (tenBand (zy p)).

Definition fineBox (p : XY Zed) :=
  rect (unitBox (zx p)) (unitBox (zy p)).

Definition tenReference (i : Zed) (p : XY Zed) :=
  bothI (strictRound (tenScale * rawX i) (den i) (zx p))
    (strictRound (tenScale * rawY i) (den i) (zy p)).

Definition TenLaw : Prop :=
  bothI (tenReference 58 readp)
    (bothI (tenReference 1724 readq)
    (bothI (tenReference 5234 readr)
    (bothI (tenReference 8281 reads)
    (tenReference 9942 readt)))).

Definition ScheduleLaw : Prop :=
  bothI (strictI 0 58)
    (bothI (strictI 58 1724)
    (bothI (strictI 1724 5234)
    (bothI (strictI 5234 8281)
    (bothI (strictI 8281 9942)
    (bothI (strictI 9942 10000)
    (TenLaw)))))).

Definition partition : Split :=
  (ty (-13787415730080)
   (py (-13858884818048)
     (ty (-13787415730084)
       (py (-13858884818052)
         (tx 135221889062000
           leaf
           (px 135047162728176
             leaf
             (ty (-13787415730086)
               (py (-13858884818054)
                 (tx 135221889062004
                   leaf
                   (px 135047162728180
                     leaf
                     (ty (-13787415730087)
                       (py (-13858884818055)
                         (tx 135221889062006
                           leaf
                           (px 135047162728182
                             leaf
                             leaf))
                         leaf)
                       leaf)))
                 leaf)
               leaf)))
         leaf)
       (py (-13858884818052)
         leaf
         leaf))
     leaf)
   leaf).

Definition LeafLaw : Prop :=
  yes (checkSplit partition (tenBox readp) (tenBox readq) (tenBox readr) (tenBox reads) (tenBox readt)).

Definition WholeLaw : Prop :=
  yes (checkSplit leaf (fineBox centerp) (fineBox centerq) (fineBox centerr) (fineBox centers) (fineBox centert)).

Theorem reference_law : ReferenceLaw.
Proof. unfold ReferenceLaw,reference,bothI,strictRound,strictI. repeat split;vm_compute;reflexivity. Qed.

Theorem rivals_law : RivalsLaw.
Proof. unfold RivalsLaw,validFit,bothI,strictI,eqI. repeat split;vm_compute;reflexivity. Qed.

Theorem coarse_law (p:nat) (lt:(p<10)%nat) : samePrint (tenPow p).
Proof.
  do 10 (destruct p as [|p]; [unfold samePrint,onePoint,shareAt,bothI,strictRound,strictI;
    repeat split;vm_compute;reflexivity | ]). lia.
Qed.

Theorem reversal_law : samePrint (tenPow 11%nat).
Proof. unfold samePrint,onePoint,shareAt,bothI,strictRound,strictI. repeat split;vm_compute;reflexivity. Qed.

Theorem ten_law : TenLaw.
Proof. unfold TenLaw,tenReference,bothI,strictRound,strictI. repeat split;vm_compute;reflexivity. Qed.

Theorem schedule_law : ScheduleLaw.
Proof. unfold ScheduleLaw,bothI. repeat split;try exact ten_law;vm_compute;reflexivity. Qed.

Theorem leaf_law : LeafLaw.
Proof. vm_compute. reflexivity. Qed.
Theorem whole_law : WholeLaw.
Proof. vm_compute. reflexivity. Qed.

Theorem band_law (n d c f g:Z) (base:strictRound n d c)
    (ok:reported g n d f) (size:1<=g) : isBound g f c.
Proof.
  unfold strictRound,strictI,absI in base. unfold reported,weakI,absI in ok.
  unfold isBound,weakI,bothI.
  assert (hd:0<d) by lia.
  assert (l:-d < 2*(n-c*d)<d) by lia.
  assert (h:-d<=2*(g*n-f*d)<=d) by lia.
  destruct (Z.eq_dec g 1) as [u|u].
  - subst g. assert (f=c).
    { destruct (Z.lt_trichotomy f c) as [l1|[l1|l1]];nia. }
    subst f. lia.
  - pose proof (proj1 (Z.mul_lt_mono_pos_l _ _ _ (Z.lt_le_trans 0 1 g eq_refl size)) (proj1 l)).
    pose proof (proj1 (Z.mul_lt_mono_pos_l _ _ _ (Z.lt_le_trans 0 1 g eq_refl size)) (proj2 l)).
    assert (t:2*d<=g*d) by nia.
    split;apply (proj2 (Z.mul_le_mono_pos_r _ _ _ hd));nia.
Qed.

Theorem decimal_law (k:nat) : 1<=tenPow k /\ tenPow (12+k)%nat = trillion*tenPow k.
Proof.
  unfold tenPow,trillion. split.
  - pose proof (Z.pow_pos_nonneg 10 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia.
  - rewrite Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity.
Qed.

From Stdlib Require Import ZArith Lia.
Require Import TimedGuard.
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
Definition twin0 : XY Zed := (844038366464105,(-86620650942425)).
Definition twin1 : XY Zed := (844176329710716,(-86564166697605)).
Definition twin2 : XY Zed := (844528597944774,(-86420010813616)).
Definition twin3 : XY Zed := (844952999857086,(-86246465970735)).
Definition twin4 : XY Zed := (845143222387436,(-86168726820737)).
Definition alternate : XY Zed := (844528597944774,(-86420010813617)).
Definition late0 : XY Zed := (84403836646411,(-8662065094242)).
Definition late1 : XY Zed := (84417632971072,(-8656416669761)).
Definition late2 : XY Zed := (84452970265441,(-8641955889595)).
Definition late3 : XY Zed := (84495299985709,(-8624646597074)).
Definition late4 : XY Zed := (84514322238744,(-8616872682074)).
Definition shift0 : XY Zed := (1688076732928229,(-173241301884849)).
Definition shift1 : XY Zed := (1688352659421431,(-173128333395211)).
Definition shift2 : XY Zed := (1689059405308829,(-172839117791909)).
Definition shift3 : XY Zed := (1689905999714171,(-172492931941471)).
Definition shift4 : XY Zed := (1690286444774889,(-172337453641489)).
Definition detFull := fullDet Z Z.add Z.mul Z.sub.
Definition cut (p q r s t : XY Zed) := deltaQ Z Z.add Z.mul Z.sub
  (lead Z Z.mul Z.sub p q r s t) (mix Z Z.mul Z.sub p q r s t) (tailQ Z Z.mul Z.sub p q r s t).
Definition major (p q r s t : XY Zed) := minor Z Z.add Z.mul Z.sub
  (diff Z Z.sub p q) (diff Z Z.sub p r) (diff Z Z.sub p s) (diff Z Z.sub p t).
Definition here := conic Z Z.add Z.mul Z.sub.

Definition retained (i : Zed) :=
  1396000 - 497*i.

Definition aRun (i : Zed) :=
  641*1396000 - retained i.

Definition aRise (i : Zed) :=
  148*1396000 + retained i.

Definition bRun (i : Zed) :=
  396*1396000 - retained i.

Definition bRise (i : Zed) :=
  438*1396000 + retained i.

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
  bothI (onePoint s 0 twin0 twin0) (bothI (onePoint s 125 twin1 twin1)
  (bothI (onePoint s 444 twin2 alternate) (bothI (onePoint s 828 twin3 twin3)
  (onePoint s 1000 twin4 twin4)))).

Definition validFit (p q r s t : XY Zed) :=
  bothI (strictI 0 (absI (major p q r s t))) (bothI (strictI 0 (absI (detFull p q r s t)))
    (bothI (eqI (here p q r s t p) 0) (bothI (eqI (here p q r s t q) 0)
    (bothI (eqI (here p q r s t r) 0) (bothI (eqI (here p q r s t s) 0)
    (eqI (here p q r s t t) 0)))))).

Definition difference (r : XY Zed) :=
  cut twin0 twin1 r twin3 twin4.

Definition ReferenceLaw : Prop :=
  bothI (reference 0 centerp) (bothI (reference 125 centerq) (bothI (reference 444 centerr)
    (bothI (reference 828 centers) (reference 1000 centert)))).

Definition RivalsLaw : Prop :=
  bothI (validFit twin0 twin1 twin2 twin3 twin4)
   (bothI (validFit twin0 twin1 alternate twin3 twin4)
   (bothI (strictI 0 (difference twin2)) (bothI (strictI (difference alternate) 0)
    (bothI (eqI (zx alternate) (zx twin2)) (eqI (zy twin2 - zy alternate) 1))))).

Definition isBound (g f c : Zed) :=
  bothI (weakI (2*g*(c-1)) (2*f-1)) (weakI (2*f+1) (2*g*(c+1))).

Definition reported (g n d f : Zed) :=
  weakI (2 * absI (g*n - f*d)) d.

Definition ElevenLaw : Prop :=
  bothI (bothI (strictRound (100000000000 * rawX 0) (den 0) (zx readp)) (strictRound (100000000000 * rawY 0) (den 0) (zy readp)))
    (bothI (bothI (strictRound (100000000000 * rawX 125) (den 125) (zx readq)) (strictRound (100000000000 * rawY 125) (den 125) (zy readq)))
    (bothI (bothI (strictRound (100000000000 * rawX 444) (den 444) (zx readr)) (strictRound (100000000000 * rawY 444) (den 444) (zy readr)))
    (bothI (bothI (strictRound (100000000000 * rawX 828) (den 828) (zx reads)) (strictRound (100000000000 * rawY 828) (den 828) (zy reads)))
    (bothI (strictRound (100000000000 * rawX 1000) (den 1000) (zx readt)) (strictRound (100000000000 * rawY 1000) (den 1000) (zy readt)))))).

Definition isLate (i : Zed) (c z : XY Zed) :=
  bothI (strictRound (100000000000 * rawX i) (den i) (zx c))
    (bothI (strictRound (100000000000 * rawY i) (den i) (zy c))
    (bothI (strictRound (zx z) 20 (zx c)) (strictRound (zy z) 20 (zy c)))).

Definition OneStepLaw : Prop :=
  bothI (isLate 0 late0 shift0)
    (bothI (isLate 125 late1 shift1)
    (bothI (isLate 445 late2 shift2)
    (bothI (isLate 828 late3 shift3)
    (bothI (isLate 1000 late4 shift4)
    (bothI (validFit late0 late1 late2 late3 late4)
    (bothI (validFit shift0 shift1 shift2 shift3 shift4)
    (bothI (strictI 0 (cut late0 late1 late2 late3 late4))
    (strictI (cut shift0 shift1 shift2 shift3 shift4) 0)))))))).

Definition ScheduleLaw : Prop :=
  bothI (strictI 0 125)
    (bothI (strictI 125 444)
    (bothI (strictI 444 828)
    (bothI (strictI 828 1000)
    (ElevenLaw)))).

Theorem reference_law : ReferenceLaw.
Proof. unfold ReferenceLaw,reference,bothI,strictRound,strictI. repeat split;vm_compute;reflexivity. Qed.

Theorem rivals_law : RivalsLaw.
Proof. unfold RivalsLaw,validFit,bothI,strictI,eqI. repeat split;vm_compute;reflexivity. Qed.

Theorem coarse_law (p:nat) (lt:(p<11)%nat) : samePrint (tenPow p).
Proof.
  do 11 (destruct p as [|p]; [unfold samePrint,onePoint,shareAt,bothI,strictRound,strictI;
    repeat split;vm_compute;reflexivity | ]). lia.
Qed.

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

Theorem eleven_law : ElevenLaw.
Proof. unfold ElevenLaw,bothI,strictRound,strictI. repeat split;vm_compute;reflexivity. Qed.

Theorem schedule_law : ScheduleLaw.
Proof. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eleven_law)))). Qed.

Theorem one_step_law : OneStepLaw.
Proof. unfold OneStepLaw,isLate,validFit,bothI,eqI,strictRound,strictI.
  repeat split;vm_compute;reflexivity.
Qed.

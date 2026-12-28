From Stdlib Require Import ZArith Lia.
Require Import Guard.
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
Definition twin0 : XY Zed := (844038366464110,(-86620650942420)).
Definition twin1 : XY Zed := (844314333993230,(-86507680669780)).
Definition twin2 : XY Zed := (844590465733440,(-86394703248043)).
Definition twin3 : XY Zed := (844866761819780,(-86281718643070)).
Definition twin4 : XY Zed := (845143222387440,(-86168726820740)).
Definition alternate : XY Zed := (844590465733440,(-86394703248044)).
Definition detFull := fullDet Z Z.add Z.mul Z.sub.
Definition cut (p q r s t : XY Zed) := deltaQ Z Z.add Z.mul Z.sub
  (lead Z Z.mul Z.sub p q r s t) (mix Z Z.mul Z.sub p q r s t) (tailQ Z Z.mul Z.sub p q r s t).
Definition major (p q r s t : XY Zed) := minor Z Z.add Z.mul Z.sub
  (diff Z Z.sub p q) (diff Z Z.sub p r) (diff Z Z.sub p s) (diff Z Z.sub p t).
Definition here := conic Z Z.add Z.mul Z.sub.

Definition retained (i : Zed) :=
  5584 - 497*i.

Definition aRun (i : Zed) :=
  641*5584 - retained i.

Definition aRise (i : Zed) :=
  148*5584 + retained i.

Definition bRun (i : Zed) :=
  396*5584 - retained i.

Definition bRise (i : Zed) :=
  438*5584 + retained i.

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
  bothI (onePoint s 0 twin0 twin0) (bothI (onePoint s 1 twin1 twin1)
  (bothI (onePoint s 2 twin2 alternate) (bothI (onePoint s 3 twin3 twin3)
  (onePoint s 4 twin4 twin4)))).

Definition validFit (p q r s t : XY Zed) :=
  bothI (strictI 0 (absI (major p q r s t))) (bothI (strictI 0 (absI (detFull p q r s t)))
    (bothI (eqI (here p q r s t p) 0) (bothI (eqI (here p q r s t q) 0)
    (bothI (eqI (here p q r s t r) 0) (bothI (eqI (here p q r s t s) 0)
    (eqI (here p q r s t t) 0)))))).

Definition difference (r : XY Zed) :=
  cut twin0 twin1 r twin3 twin4.

Definition ReferenceLaw : Prop :=
  bothI (reference 0 centerp) (bothI (reference 1 centerq) (bothI (reference 2 centerr)
    (bothI (reference 3 centers) (reference 4 centert)))).

Definition RivalsLaw : Prop :=
  bothI (validFit twin0 twin1 twin2 twin3 twin4)
   (bothI (validFit twin0 twin1 alternate twin3 twin4)
   (bothI (strictI 0 (difference twin2)) (bothI (strictI (difference alternate) 0)
    (bothI (eqI (zx alternate) (zx twin2)) (eqI (zy twin2 - zy alternate) 1))))).

Definition isBound (g f c : Zed) :=
  bothI (weakI (2*g*(c-1)) (2*f-1)) (weakI (2*f+1) (2*g*(c+1))).

Definition reported (g n d f : Zed) :=
  weakI (2 * absI (g*n - f*d)) d.

Theorem reference_law : ReferenceLaw.
Proof. unfold ReferenceLaw,reference,bothI,strictRound,strictI. repeat split;vm_compute;reflexivity. Qed.

Theorem rivals_law : RivalsLaw.
Proof. unfold RivalsLaw,validFit,bothI,strictI,eqI. repeat split;vm_compute;reflexivity. Qed.

Theorem coarse_law (p:nat) (lt:(p<12)%nat) : samePrint (tenPow p).
Proof.
  do 12 (destruct p as [|p]; [unfold samePrint,onePoint,shareAt,bothI,strictRound,strictI;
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

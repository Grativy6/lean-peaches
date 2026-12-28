From Stdlib Require Import Reals Lra Lia List.
Require Import Guard Reports Precision TwoDials OneEllipse.
Open Scope R_scope.


Theorem real_threshold (s:Ticks) (p:Plan s) (n:nat) :
    Threshold R 0 Rplus Rmult Rminus Rle Rlt IZR s n.
Proof.
  apply (OneEllipse.precision_law R 0 1 Rplus Rmult Rminus Ropp RTheory Rle Rlt IZR).
  all: try exact IZR_lt.
  all: try exact IZR_le.
  all: try exact minus_IZR.
  all: try exact mult_IZR.
  all: try exact Rmult_integral_contrapositive_currified.
  all: try reflexivity.
  all: intros;try nra.
  exact p.
Qed.

Theorem real_exclusion (s:Ticks) (p:Plan s) (k:nat) (a b c d e f : R)
    (nz:Nonzero R 0 a b c d e f)
    (ok:Allowed R 0 Rplus Rmult Rle IZR s (tenPow k) a b c d e f) :
    Proper R 0 Rplus Rmult Rminus Rlt a b c d e f.
Proof.
  destruct (real_threshold s p (12+k)) as [[h _]|[_ [j [h [_ fits]]]]].
  - lia.
  - assert (j=k) by lia. subst j. exact (fits _ _ _ _ _ _ nz ok).
Qed.

Local Abbreviation window := (InsideScaled R Rmult Rle IZR).
Local Abbreviation eval := (through R Rplus Rmult).

(* Actual coordinates in the unscaled axes. The point on the conic need only
   be somewhere inside each box, independently at each reading. *)
Definition Reads (s:Ticks) (n:nat) (a b c d e f:R) :=
  forall i, In i s -> exists u v:Z, exists x y:R,
    reported (tenPow n) (longRawX i) (longDen i) u /\
    reported (tenPow n) (longRawY i) (longDen i) v /\
    window (tenPow n) u x /\ window (tenPow n) v y /\
    eval a b c d e f (x,y) = 0.

Theorem scale_window (g f:Z) (x:R) (w:window (trillion*g)%Z f x) :
    window g f (IZR trillion*x).
Proof.
  unfold InsideScaled in *.
  replace (IZR (2*g) * (IZR trillion*x)) with (IZR (2*(trillion*g))*x).
  - exact w.
  - repeat rewrite mult_IZR. ring.
Qed.

Theorem real_proper (s:Ticks) (p:Plan s) (n:nat) (high:(12<=n)%nat)
    (a b c d e f:R) (nz:Nonzero R 0 a b c d e f) (h:Reads s n a b c d e f) :
    Proper R 0 Rplus Rmult Rminus Rlt a b c d e f.
Proof.
  set (k:=(n-12)%nat).
  assert (nn:n=(12+k)%nat) by (unfold k;lia).
  assert (scale:tenPow n=(trillion*tenPow k)%Z) by (rewrite nn;apply decimal_law).
  set (T:=IZR trillion).
  assert (pos:T<>0) by (unfold T;apply not_0_IZR;discriminate).
  assert (nz':Nonzero R 0 a b c (d*T) (e*T) (f*T*T)).
  { intros [ha [hb [hc [hd [he hf]]]]]. apply nz.
    apply Rmult_integral in hd,he,hf. destruct hf as [hf|hf];[apply Rmult_integral in hf|];tauto. }
  assert (ok:Allowed R 0 Rplus Rmult Rle IZR s (tenPow k) a b c (d*T) (e*T) (f*T*T)).
  { intros i hi. destruct (h i hi) as [u [v [x [y [hx [hy [wx [wy fit]]]]]]]].
    rewrite scale in hx,hy,wx,wy.
    unfold reported in hx,hy.
    replace ((trillion*tenPow k)*longRawX i)%Z with (tenPow k*(trillion*longRawX i))%Z in hx by ring.
    replace ((trillion*tenPow k)*longRawY i)%Z with (tenPow k*(trillion*longRawY i))%Z in hy by ring.
    exists (T*x,T*y). split.
    - exists u,v. exact (conj hx (conj hy (conj (scale_window _ _ _ wx) (scale_window _ _ _ wy)))).
    - replace (eval a b c (d*T) (e*T) (f*T*T) (T*x,T*y)) with (T*T*eval a b c d e f (x,y)).
      + rewrite fit. ring.
      + unfold through,evalQ,Guard.x,Guard.y. cbn [fst snd]. ring. }
  destruct (real_exclusion _ p _ _ _ _ _ _ _ nz' ok) as [disc0 det0].
  split. exact disc0. intro bad. apply det0.
  replace (full R Rplus Rmult Rminus a b c (d*T) (e*T) (f*T*T))
    with (T*T*full R Rplus Rmult Rminus a b c d e f).
  - rewrite bad. ring.
  - unfold full,detQ. ring.
Qed.

Theorem rational_window (scale a z u:Z) (hz:(0<z)%Z)
    (w:reported scale a z u) : window scale u (IZR a/IZR z).
Proof.
  unfold reported,weakI,absI in w.
  pose proof (proj1 (Z.abs_le _ _) (Z.le_refl (Z.abs (scale*a-u*z)))).
  assert (pos:0<IZR z) by (apply IZR_lt;exact hz).
  unfold InsideScaled. split;apply (Rmult_le_reg_r (IZR z));try exact pos;
    replace (IZR (2*scale)*(IZR a/IZR z)*IZR z) with (IZR (2*scale)*IZR a) by (field;lra);
    repeat rewrite <- mult_IZR;apply IZR_le;nia.
Qed.

Theorem rational_curve (a b c d e f x y z:Z) (hz:(0<z)%Z)
    (h:hom a b c d e f x y z = 0%Z) :
    eval (IZR a) (IZR b) (IZR c) (IZR d) (IZR e) (IZR f) (IZR x/IZR z,IZR y/IZR z) = 0.
Proof.
  assert (nz:IZR z<>0) by (apply not_0_IZR;lia).
  replace (eval (IZR a) (IZR b) (IZR c) (IZR d) (IZR e) (IZR f) (IZR x/IZR z,IZR y/IZR z))
    with (IZR (hom a b c d e f x y z)/(IZR z*IZR z)).
  - rewrite h. change (0/(IZR z*IZR z)=0). field. exact nz.
  - unfold hom,through,evalQ,Guard.x,Guard.y. cbn [fst snd].
    repeat rewrite plus_IZR. repeat rewrite mult_IZR. repeat rewrite plus_IZR. repeat rewrite mult_IZR.
    field. exact nz.
Qed.

Theorem real_parent (s:Ticks) (p:Plan s) (n:nat) :
    Reads s n (IZR 290) (IZR (-1623)) (IZR (-245)) (IZR (-198825)) (IZR 274110) (IZR (-131857839)).
Proof.
  intros i hi. destruct (parent_law s p i hi (tenPow n)) as [pos [fit [u [v [a b]]]]].
  exists u,v,(IZR (longRawX i)/IZR (longDen i)),(IZR (longRawY i)/IZR (longDen i)).
  exact (conj a (conj b (conj (rational_window _ _ _ _ pos a) (conj (rational_window _ _ _ _ pos b)
    (rational_curve _ _ _ _ _ _ _ _ _ pos fit))))).
Qed.

Theorem real_rival (s:Ticks) (p:Plan s) (n:nat) (lo:(n<12)%nat) :
    Reads s n (IZR ovalA) (IZR ovalB) (IZR ovalC) (IZR ovalD) (IZR ovalE) (IZR ovalF).
Proof.
  intros i hi. destruct (proj2 (TwoDials.rivals_law s p n lo) i hi)
    as [[_ [pos [_ fit]]] [[a b] [c d]]].
  unfold strictRound,strictI in a,b,c,d.
  exists (nearest (tenPow n*longRawX i)%Z (longDen i)),(nearest (tenPow n*longRawY i)%Z (longDen i)),
    (IZR (secondX i)/IZR (secondD i)),(IZR (secondY i)/IZR (secondD i)).
  split. exact (Z.lt_le_incl _ _ a). split. exact (Z.lt_le_incl _ _ c).
  split. apply rational_window. exact pos. exact (Z.lt_le_incl _ _ b).
  split. apply rational_window. exact pos. exact (Z.lt_le_incl _ _ d).
  apply rational_curve. exact pos. exact fit.
Qed.

Definition Forces (s:Ticks) (n:nat) :=
  forall a b c d e f:R, Nonzero R 0 a b c d e f -> Reads s n a b c d e f ->
    Proper R 0 Rplus Rmult Rminus Rlt a b c d e f.

Theorem only_from_twelve (s:Ticks) (p:Plan s) (n:nat) : Forces s n <-> (12<=n)%nat.
Proof.
  split.
  - intro h. destruct (Nat.lt_ge_cases n 12) as [lo|ok];try exact ok.
    assert (nz:Nonzero R 0 (IZR ovalA) (IZR ovalB) (IZR ovalC) (IZR ovalD) (IZR ovalE) (IZR ovalF)).
    { intros [z _]. absurd (IZR ovalA=0). apply not_0_IZR. discriminate. exact z. }
    destruct (h _ _ _ _ _ _ nz (real_rival s p n lo)) as [impossible _].
    assert (neg:IZR (disc ovalA ovalB ovalC)<0).
    { apply IZR_lt. exact (proj1 (proj2 opposite_law)). }
    assert (eq:IZR (disc ovalA ovalB ovalC) = deltaQ R Rplus Rmult Rminus (IZR ovalA) (IZR ovalB) (IZR ovalC)).
    { unfold disc,deltaQ. rewrite minus_IZR. repeat rewrite mult_IZR. change (IZR 4) with 4. ring. }
    rewrite eq in neg. exact (False_ind _ (Rlt_asym _ _ impossible neg)).
  - intros high. exact (real_proper s p n high).
Qed.

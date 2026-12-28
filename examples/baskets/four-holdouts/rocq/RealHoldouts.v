From Stdlib Require Import Reals Lra Lia List.
Require Import Guard Reports Precision TwoDials OneEllipse RealDials GridDuel FourHoldouts.
Open Scope R_scope.


Theorem all_threshold (s:Ticks) (p:Clock s) (n:nat) :
    Verdict R 0 Rplus Rmult Rminus Rle Rlt IZR s n.
Proof.
  apply (FourHoldouts.precision_law R 0 1 Rplus Rmult Rminus Ropp RTheory Rle Rlt IZR).
  all: try exact IZR_lt.
  all: try exact IZR_le.
  all: try exact minus_IZR.
  all: try exact mult_IZR.
  all: try exact Rmult_integral_contrapositive_currified.
  all: try reflexivity.
  all: intros;try nra.
  exact p.
Qed.

Theorem all_exclusion (s:Ticks) (p:Clock s) (k:nat) (a b c d e f : R)
    (nz:Nonzero R 0 a b c d e f)
    (ok:Allowed R 0 Rplus Rmult Rle IZR s (tenPow k) a b c d e f) :
    Proper R 0 Rplus Rmult Rminus Rlt a b c d e f.
Proof.
  destruct (all_threshold s p (12+k)) as [[h _]|[_ [j [h [_ fits]]]]].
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


Theorem all_proper (s:Ticks) (p:Clock s) (n:nat) (high:(12<=n)%nat)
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
  destruct (all_exclusion _ p _ _ _ _ _ _ _ nz' ok) as [disc0 det0].
  split. exact disc0. intro bad. apply det0.
  replace (full R Rplus Rmult Rminus a b c (d*T) (e*T) (f*T*T))
    with (T*T*full R Rplus Rmult Rminus a b c d e f).
  - rewrite bad. ring.
  - unfold full,detQ. ring.
Qed.


Definition Meets (i : Zed) :=
  exists x y:R,
    window coarse (nearest (coarse*longRawX i)%Z (longDen i)) x /\
    window coarse (nearest (coarse*longRawY i)%Z (longDen i)) y /\
    eval (IZR ovalA) (IZR ovalB) (IZR ovalC) (IZR ovalD) (IZR ovalE) (IZR ovalF) (x,y) = 0.

Theorem old_fit (i : Zed) (h : In i remain) : Meets i.
Proof.
  destruct (prior_spec i h) as [pos [fit [[_ hx] [_ hy]]]].
  exists (IZR (oldX i)/IZR (oldD i)),(IZR (oldY i)/IZR (oldD i)).
  split. apply rational_window. exact pos. apply Z.lt_le_incl. exact hx.
  split. apply rational_window. exact pos. apply Z.lt_le_incl. exact hy.
  apply rational_curve. exact pos. exact fit.
Qed.

Theorem old_excluded (i : Zed) (h : In i miss) : ~ Meets i.
Proof.
  intros [x [y [[xl xu] [[yl yu] eq]]]].
  set (u:=IZR (highX i)-IZR denom*x). set (v:=IZR denom*y-IZR (lowY i)).
  assert (hu:0<=u) by (unfold u,highX,denom;lra).
  assert (hv:0<=v) by (unfold v,lowY,denom;lra).
  assert (hw:v<=IZR 2).
  { unfold v,lowY,denom. rewrite minus_IZR. rewrite plus_IZR in yu. change (IZR 2) with 2. lra. }
  assert (neg:firstAt R Rplus Rmult Rminus IZR i u v < 0).
  { apply (exclusion_law R 0 1 Rplus Rmult Rminus Ropp RTheory Rle Rlt IZR).
    all: try exact IZR_lt.
    all: try exact IZR_le.
    all: try exact plus_IZR.
    all: try exact mult_IZR.
    all: try reflexivity.
    all: try assumption.
    all: intros;nra. }
  assert (idn:firstAt R Rplus Rmult Rminus IZR i u v =
    IZR denom*IZR denom*eval (IZR ovalA) (IZR ovalB) (IZR ovalC) (IZR ovalD) (IZR ovalE) (IZR ovalF) (x,y)).
  { unfold firstAt,form,u,v,through,evalQ,Guard.x,Guard.y. cbn [fst snd]. ring. }
  rewrite idn,eq in neg. lra.
Qed.

Theorem old_iff (i : Zed) (h : In i grid) : Meets i <-> ~In i miss.
Proof.
  split. intros yes bad. exact (old_excluded i bad yes).
  intro ok. destruct (cover_law i h) as [bad|g]. contradiction. exact (old_fit i g).
Qed.

Theorem clock_iff (s:Ticks) (p:Clock s) :
    (forall i, In i s -> Meets i) <-> (forall i, In i s -> ~In i miss).
Proof.
  split;intros h i hi;apply (old_iff i (proj2 p i hi));auto.
Qed.
Theorem all_parent (s:Ticks) (p:Clock s) (n:nat) :
    Reads s n (IZR 290) (IZR (-1623)) (IZR (-245)) (IZR (-198825)) (IZR 274110) (IZR (-131857839)).
Proof.
  intros i hi. destruct (GridDuel.incidence_spec i (proj2 p i hi)) as [pos [_ [fit _]]].
  set (u:=nearest (tenPow n*longRawX i)%Z (longDen i)).
  set (v:=nearest (tenPow n*longRawY i)%Z (longDen i)).
  pose proof (nearest_law (tenPow n*longRawX i)%Z (longDen i) pos) as a.
  pose proof (nearest_law (tenPow n*longRawY i)%Z (longDen i) pos) as b.
  exists u,v,(IZR (longRawX i)/IZR (longDen i)),(IZR (longRawY i)/IZR (longDen i)).
  exact (conj a (conj b (conj (rational_window _ _ _ _ pos a) (conj (rational_window _ _ _ _ pos b)
    (rational_curve _ _ _ _ _ _ _ _ _ pos fit))))).
Qed.

Theorem all_rival (s:Ticks) (p:Clock s) (n:nat) (lo:(n<12)%nat) :
    Reads s n (IZR nextA) (IZR nextB) (IZR nextC) (IZR nextD) (IZR nextE) (IZR nextF).
Proof.
  intros i hi. destruct (proj2 (proj2 (duel_law n lo)) i (proj2 p i hi))
    as [[_ [pos [_ fit]]] [[a b] [c d]]].
  unfold strictRound,strictI in a,b,c,d.
  exists (nearest (tenPow n*longRawX i)%Z (longDen i)),(nearest (tenPow n*longRawY i)%Z (longDen i)),
    (IZR (newX i)/IZR (newD i)),(IZR (newY i)/IZR (newD i)).
  split. exact (Z.lt_le_incl _ _ a). split. exact (Z.lt_le_incl _ _ c).
  split. apply rational_window. exact pos. exact (Z.lt_le_incl _ _ b).
  split. apply rational_window. exact pos. exact (Z.lt_le_incl _ _ d).
  apply rational_curve. exact pos. exact fit.
Qed.

Theorem grid_iff (s:Ticks) (p:Clock s) (n:nat) : Forces s n <-> (12<=n)%nat.
Proof.
  split.
  - intro h. destruct (Nat.lt_ge_cases n 12) as [lo|ok];try exact ok.
    assert (nz:Nonzero R 0 (IZR nextA) (IZR nextB) (IZR nextC) (IZR nextD) (IZR nextE) (IZR nextF)).
    { intros [z _]. absurd (IZR nextA=0). apply not_0_IZR. discriminate. exact z. }
    destruct (h _ _ _ _ _ _ nz (all_rival s p n lo)) as [impossible _].
    assert (neg:IZR (disc nextA nextB nextC)<0).
    { apply IZR_lt. exact (proj1 proper_law). }
    assert (eq:IZR (disc nextA nextB nextC) = deltaQ R Rplus Rmult Rminus (IZR nextA) (IZR nextB) (IZR nextC)).
    { unfold disc,deltaQ. rewrite minus_IZR. repeat rewrite mult_IZR. change (IZR 4) with 4. ring. }
    rewrite eq in neg. exact (False_ind _ (Rlt_asym _ _ impossible neg)).
  - intros high. exact (all_proper s p n high).
Qed.

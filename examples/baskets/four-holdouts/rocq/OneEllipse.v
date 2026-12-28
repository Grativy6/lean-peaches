From Stdlib Require Import ZArith Ring Lia.
Require Import Guard Reports Precision TwoDials.
From Stdlib Require Import List.
Section Scalar.
Variable K : Type.
Variables zero one : K.
Variables plus times minus : K -> K -> K.
Variable neg : K -> K.
Variable law : ring_theory zero one plus times minus neg eq.
Add Ring local_ring : law.
Local Infix "+" := plus.
Local Infix "*" := times.
Local Infix "-" := minus.
Local Notation "- a" := (neg a).

Variables below smaller : K -> K -> Prop.
Variable inject : Z -> K.
Local Infix "<=" := below.
Local Infix "<" := smaller.
Hypothesis add_nn : forall a b, zero<=a -> zero<b -> zero<a+b.
Hypothesis lt_left : forall a b c, a<b -> b<=c -> a<c.
Hypothesis lt_right : forall a b c, a<=b -> b<c -> a<c.
Hypothesis weak : forall a b, a<b -> a<=b.
Hypothesis sub_mono : forall a b c d, a<=b -> d<=c -> a-c<=b-d.
Hypothesis prod_mono : forall a b c d, zero<=a -> a<=b -> zero<=c -> c<=d -> a*c<=b*d.
Hypothesis positive_mul : forall a b, zero<a -> zero<b -> zero<a*b.
Hypothesis positive_sum : forall a b, zero<a -> zero<b -> zero<a+b.
Hypothesis positive_sub : forall a b, a<b -> zero<b-a.
Hypothesis negative_sub : forall a b, a<b -> a-b<zero.
Hypothesis square_nn : forall a, zero<=a*a.
Hypothesis positive_neg : forall a, a<zero -> zero< -a.
Hypothesis cast_lt : forall a b, (a<b)%Z -> inject a < inject b.
Hypothesis cast_zero : inject 0%Z = zero.
Hypothesis cast_sub : forall a b, inject (a-b)%Z = inject a - inject b.
Hypothesis cast_mul : forall a b, inject (a*b)%Z = inject a * inject b.


Hypothesis le_transitive : forall a b c,a<=b -> b<=c -> a<=c.
Hypothesis cast_le : forall a b,(a<=b)%Z -> inject a <= inject b.
Hypothesis cancel_pos : forall p a b,zero<p -> p*a<=p*b -> a<=b.


Local Abbreviation Scaled := (InsideScaled K times below inject).
Local Abbreviation Boxed := (inside K below inject).
Local Abbreviation Locus := (Certified K zero plus times minus smaller).
Local Abbreviation X := (Guard.x K).
Local Abbreviation Y := (Guard.y K).




Hypothesis cancel_zero : forall m u:K, m<zero -> u*m=zero -> u=zero.
Hypothesis apart : forall a b:K, a<>zero -> b<>zero -> a*b<>zero.
Hypothesis square_pos : forall x:K,x<>zero -> zero<x*x.
Hypothesis cancel_square : forall u v:K,zero<u*u*v -> zero<v.
Hypothesis pos_ne : forall a:K,zero<a -> a<>zero.
Local Abbreviation delta := (deltaQ K plus times minus).
Local Abbreviation sized := (detQ K plus times minus).
Local Abbreviation value := (evalQ K plus times).
Local Abbreviation move := (diff K minus).

Definition shiftX (a b d : K) (p : XY K) :=
  (a+a)*X p + b*Y p + d.

Definition shiftY (b c e : K) (p : XY K) :=
  (c+c)*Y p + b*X p + e.

Definition full (a b c d e f : K) :=
  sized a b c d e + delta a b c*f.

Definition through (a b c d e f : K) (p : XY K) :=
  value a b c d e p + f.

Definition Hit (g i : Zed) (p : XY K) :=
  exists u v:Zed, reported g (trillion*longRawX i)%Z (longDen i) u /\
    reported g (trillion*longRawY i)%Z (longDen i) v /\
    Scaled g u (X p) /\ Scaled g v (Y p).

Definition Allowed (s : Ticks) (g : Zed) (a b c d e f : K) :=
  forall i, In i s -> exists p : XY K, Hit g i p /\ through a b c d e f p = zero.

Definition Proper (a b c d e f : K) := zero < delta a b c /\ full a b c d e f <> zero.

Definition Nonzero (a b c d e f : K) :=
  ~ (a=zero /\ b=zero /\ c=zero /\ d=zero /\ e=zero /\ f=zero).

Theorem hit_law (g j : Zed) (p : XY K) (h : Hit g (12*j)%Z p) :
    Compatible K times below inject g j p.
Proof.
  destruct h as [u [v [ha [hb [hx hy]]]]].
  destruct (quarters_law j) as [xx [yy zz]].
  rewrite xx,zz in ha. rewrite yy,zz in hb.
  exists u,v. exact (conj (proj1 (cancel_law _ _ _ _) ha) (conj (proj1 (cancel_law _ _ _ _) hb) (conj hx hy))).
Qed.

Theorem shift_law (a b c d e f : K) (p q : XY K)
    (first : through a b c d e f p = zero) (other : through a b c d e f q = zero) :
    value a b c (shiftX a b d p) (shiftY b c e p) (move p q) = zero.
Proof.
  replace (value a b c (shiftX a b d p) (shiftY b c e p) (move p q))
    with (through a b c d e f q - through a b c d e f p).
  - rewrite other,first. ring.
  - unfold through,shiftX,shiftY,evalQ,diff,dx,dy,Guard.x,Guard.y,pair. simpl. ring.
Qed.

Theorem translate_law (a b c d e f : K) (p : XY K)
    (onP : through a b c d e f p = zero) :
    sized a b c (shiftX a b d p) (shiftY b c e p) = full a b c d e f.
Proof.
  replace (sized a b c (shiftX a b d p) (shiftY b c e p))
    with (full a b c d e f - delta a b c * through a b c d e f p).
  - rewrite onP. ring.
  - unfold full,through,evalQ,deltaQ,detQ,shiftX,shiftY. ring.
Qed.

Theorem factors_law (a b c d e A B C D E : K)
    (h : A*b=a*B /\ A*c=a*C /\ A*d=a*D /\ A*e=a*E) :
    A*A*delta a b c = a*a*delta A B C /\
    A*A*A*sized a b c d e = a*a*a*sized A B C D E.
Proof.
  destruct h as [h1 [h2 [h3 h4]]].
  split.
  - replace (A*A*delta a b c) with (delta (A*a) (A*b) (A*c)) by (unfold deltaQ;ring).
    rewrite h1,h2. unfold deltaQ. ring.
  - replace (A*A*A*sized a b c d e) with (sized (A*a) (A*b) (A*c) (A*d) (A*e)) by (unfold detQ;ring).
    rewrite h1,h2,h3,h4. unfold detQ. ring.
Qed.

Theorem transfer_law (a b c d e A B C D E : K)
    (nz : a <> zero) (hd : zero < delta A B C) (ht : zero < sized A B C D E)
    (h : A*b=a*B /\ A*c=a*C /\ A*d=a*D /\ A*e=a*E) :
    zero < delta a b c /\ sized a b c d e <> zero.
Proof.
  destruct (factors_law _ _ _ _ _ _ _ _ _ _ h) as [p q].
  split.
  - apply (cancel_square A). rewrite p. exact (positive_mul _ _ (square_pos _ nz) hd).
  - assert (r:a*a*a*sized A B C D E <> zero).
    { exact (apart _ _ (apart _ _ (apart _ _ nz nz) nz) (pos_ne _ ht)). }
    rewrite <- q in r. intro z. rewrite z in r. apply r;ring.
Qed.

Theorem anchor_law (p q r s t : XY K) (a b c d e f : K)
    (c5 : Locus p q r s t) (nz : Nonzero a b c d e f)
    (hp : through a b c d e f p = zero) (hq : through a b c d e f q = zero)
    (hr : through a b c d e f r = zero) (hs : through a b c d e f s = zero)
    (ht : through a b c d e f t = zero) : Proper a b c d e f.
Proof.
  pose proof (conj (shift_law _ _ _ _ _ _ _ _ hp hq)
    (conj (shift_law _ _ _ _ _ _ _ _ hp hr) (conj (shift_law _ _ _ _ _ _ _ _ hp hs)
           (shift_law _ _ _ _ _ _ _ _ hp ht)))) as fits.
  pose proof (Guard.uniqueness_law K zero one plus times minus neg law smaller cancel_zero
    _ _ _ _ _ _ _ _ _ _ c5 fits) as u.
  assert (ha:a<>zero).
  { intro z. rewrite z in fits.
    destruct (Guard.kernel_law K zero one plus times minus neg law smaller cancel_zero
      _ _ _ _ _ _ _ _ (proj1 (proj2 c5)) fits) as [b0 [c0 [d0 e0]]].
    subst a b c.
    unfold shiftX in d0. unfold shiftY in e0.
    assert (dd:d=zero) by (rewrite <- d0;ring). subst d.
    assert (ee:e=zero) by (rewrite <- e0;ring). subst e.
    apply nz. repeat split. unfold through,evalQ in hp.
    replace (zero*X p*X p+zero*X p*Y p+zero*Y p*Y p+zero*X p+zero*Y p+f)
      with f in hp by ring. exact hp. }
  unfold Proper. rewrite <- (translate_law _ _ _ _ _ _ _ hp).
  exact (transfer_law _ _ _ _ _ _ _ _ _ _ ha
    (proj1 (proj2 (proj2 c5))) (proj2 (proj2 (proj2 c5))) u).
Qed.

Theorem forces_law (s : Ticks) (hq : Anchors s) (k : nat) (a b c d e f : K)
    (nz : Nonzero a b c d e f) (ok : Allowed s (tenPow k) a b c d e f) :
    Proper a b c d e f.
Proof.
  destruct hq as [i [j [l [m n]]]].
  destruct (ok _ i) as [p [xp hp]].
  destruct (ok _ j) as [q [xq hq]].
  destruct (ok _ l) as [r [xr hr]].
  destruct (ok _ m) as [u [xs hs]].
  destruct (ok _ n) as [t [xt ht]].
  pose proof (twelve_law K zero one plus times minus neg law below smaller inject
    add_nn lt_left lt_right weak sub_mono prod_mono positive_mul positive_sum positive_sub negative_sub
    square_nn positive_neg cast_lt cast_zero cast_sub cast_mul le_transitive cast_le cancel_pos) as cert.
  apply (anchor_law p q r u t a b c d e f);try assumption.
  apply (cert k). exact (conj (hit_law _ 0%Z p xp) (conj (hit_law _ 1%Z q xq)
    (conj (hit_law _ 2%Z r xr) (conj (hit_law _ 3%Z u xs) (hit_law _ 4%Z t xt))))).
Qed.

Definition Threshold (s : Ticks) (n : nat) :=
  ((n<12)%nat /\ Duel s n) \/
  ((12<=n)%nat /\ exists k, n = (12+k)%nat /\ tenPow n = (trillion*tenPow k)%Z /\
    forall a b c d e f:K, Nonzero a b c d e f -> Allowed s (tenPow k) a b c d e f -> Proper a b c d e f).

Theorem precision_law (s : Ticks) (p : Plan s) (n : nat) : Threshold s n.
Proof.
  destruct (Nat.lt_ge_cases n 12) as [h|h].
  - left. exact (conj h (TwoDials.rivals_law s p n h)).
  - right. split. exact h. exists (n-12)%nat.
    assert (e:n=(12+(n-12))%nat) by lia.
    split. exact e. split. rewrite <- (proj2 (decimal_law (n-12)%nat)),<-e. reflexivity.
    exact (forces_law s (anchors_law s p) (n-12)%nat).
Qed.
End Scalar.

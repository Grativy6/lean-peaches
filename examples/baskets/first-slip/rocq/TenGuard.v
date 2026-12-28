From Stdlib Require Import ZArith Ring Bool.
Definition Zed := Z.
Definition Band := (Z*Z)%type.
Definition lo (i:Band) := fst i.
Definition hi (i:Band) := snd i.
Definition iv (a b:Z) : Band := (a,b).
Definition ltI (a b:Z) := (a<b)%Z.
Definition addI (a b:Z) := (a+b)%Z.
Definition subI (a b:Z) := (a-b)%Z.
Definition mulI (a b:Z) := (a*b)%Z.
Definition unitI := 1%Z.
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
Definition XY (A:Type) := (A*A)%type.
Definition x (p:XY K) := fst p.
Definition y (p:XY K) := snd p.
Definition pair (a b:K) : XY K := (a,b).


Definition zx (p:XY Zed) := fst p.
Definition zy (p:XY Zed) := snd p.
Definition Rect := XY Band.
Definition rect (x y:Band) : Rect := (x,y).
Definition bx (r:Rect) := fst r.
Definition byy (r:Rect) := snd r.
Definition checkI := Z.ltb.
Definition zeroI := 0%Z.
Definition andB := andb.
Definition yes (p:bool) := p=true.

Definition dx (p q : XY K) :=
  x q - x p.

Definition dy (p q : XY K) :=
  y q - y p.

Definition dk (p q : XY K) :=
  dx p q - dy p q.

Definition turn (p q r : XY K) :=
  dx q r * dy p q - dx p q * dy q r.

Definition firstW (p q r s t : XY K) :=
  turn p r t * turn q r s.

Definition secondW (p q r s t : XY K) :=
  turn p q r * turn r s t.

Definition diff (p q : XY K) :=
  pair (dx p q) (dy p q).

Definition triple (a b c : XY K) :=
  y a*y a*(x b*y c - x c*y b) - x a*(y b*y b*y c - y c*y c*y b)
  + y a*(y b*y b*x c - y c*y c*x b).

Definition xy (p : XY K) :=
  x p * y p.

Definition minor (a b c d : XY K) :=
  xy a * triple b c d - xy b * triple a c d + xy c * triple a b d - xy d * triple a b c.

Definition lead (p q r s t : XY K) :=
  secondW p q r s t * (dy p t * dy q s) - firstW p q r s t * (dy p q * dy s t).

Definition along (p q r s t : XY K) :=
  secondW p q r s t * (dk p t * dk q s) - firstW p q r s t * (dk p q * dk s t).

Definition tailQ (p q r s t : XY K) :=
  secondW p q r s t * (dx p t * dx q s) - firstW p q r s t * (dx p q * dx s t).

Definition mix (p q r s t : XY K) :=
  along p q r s t - lead p q r s t - tailQ p q r s t.

Definition linX (p q r s t : XY K) :=
  secondW p q r s t * turn p q s * dy p t - firstW p q r s t * turn p s t * dy p q.

Definition linY (p q r s t : XY K) :=
  firstW p q r s t * turn p s t * dx p q - secondW p q r s t * turn p q s * dx p t.

Definition evalQ (a b c d e : K) (z : XY K) :=
  a*x z*x z + b*x z*y z + c*y z*y z + d*x z + e*y z.

Definition conic (p q r s t z : XY K) :=
  evalQ (lead p q r s t) (mix p q r s t) (tailQ p q r s t) (linX p q r s t)
        (linY p q r s t) (diff p z).

Definition deltaQ (a b c : K) :=
  b*b - (a+a)*(c+c).

Definition detQ (a b c d e : K) :=
  a*e*e - b*d*e + c*d*d.

Definition fullDet (p q r s t : XY K) :=
  detQ (lead p q r s t) (mix p q r s t) (tailQ p q r s t) (linX p q r s t) (linY p q r s t).

Definition areaProduct (p q r s t : XY K) :=
  firstW p q r s t * secondW p q r s t * turn p q t * turn p q s *
    turn p s t * turn q s t * (firstW p q r s t + secondW p q r s t).

Definition pencil (p q r s t z : XY K) :=
  firstW p q r s t * turn p q z * turn t s z +
    secondW p q r s t * turn p t z * turn q s z.

Definition unitBox (n : Zed) :=
  iv (subI n unitI) (addI n unitI).

Definition minusBox (a b : Band) :=
  iv (subI (lo a) (hi b)) (subI (hi a) (lo b)).

Definition productBox (a b : Band) :=
  iv (mulI (lo a) (lo b)) (mulI (hi a) (hi b)).

Definition boxX (p q : Rect) :=
  minusBox (bx q) (bx p).

Definition boxY (p q : Rect) :=
  minusBox (byy q) (byy p).

Definition boxK (p q : Rect) :=
  minusBox (boxX p q) (boxY p q).

Definition boxTurn (p q r : Rect) :=
  minusBox (productBox (boxX q r) (boxY p q)) (productBox (boxX p q) (boxY q r)).

Definition tilt (p q : XY K) :=
  dk p q - dy p q.

Definition testRay (p q r s t : XY K) :=
  secondW p q r s t * (tilt p t * tilt q s) - firstW p q r s t * (tilt p q * tilt s t).

Definition boxTilt (p q : Rect) :=
  minusBox (boxK p q) (boxY p q).

Definition rayStep (p q : XY K) :=
  dy p q - (tilt p q + tilt p q).

Definition probeQ (p q r s t : XY K) :=
  secondW p q r s t * (rayStep p t * rayStep q s) - firstW p q r s t * (rayStep p q * rayStep s t).

Definition boxStep (p q : Rect) :=
  minusBox (minusBox (boxY p q) (boxTilt p q)) (boxTilt p q).

Definition positiveI (i : Band) :=
  checkI zeroI (lo i).

Definition readyT (p q r : Rect) :=
  andB (positiveI (boxX q r))
    (andB (positiveI (boxY p q))
    (andB (positiveI (boxX p q))
    (andB (positiveI (boxY q r))
    (positiveI (boxTurn p q r))))).

Definition vFirst (p q r s t : Rect) :=
  productBox (boxTurn p r t) (boxTurn q r s).

Definition vSecond (p q r s t : Rect) :=
  productBox (boxTurn p q r) (boxTurn r s t).

Definition dySmall (p q s t : Rect) :=
  productBox (boxY p q) (boxY s t).

Definition dyLarge (p q s t : Rect) :=
  productBox (boxY p t) (boxY q s).

Definition fineSmall (p q s t : Rect) :=
  productBox (boxStep p q) (boxStep s t).

Definition fineLarge (p q s t : Rect) :=
  productBox (boxStep p t) (boxStep q s).

Definition turnsOK (p q r s t : Rect) :=
  andB (readyT p q s)
    (andB (readyT p q t)
    (andB (readyT p s t)
    (andB (readyT q s t)
    (andB (readyT p r t)
    (andB (readyT q r s)
    (andB (readyT p q r)
    (readyT r s t))))))).

Definition legsOK (p q s t : Rect) :=
  andB (positiveI (boxY p q))
    (andB (positiveI (boxY s t))
    (andB (positiveI (boxY p t))
    (andB (positiveI (boxY q s))
    (andB (positiveI (boxStep p q))
    (andB (positiveI (boxStep s t))
    (andB (positiveI (boxStep p t))
    (positiveI (boxStep q s)))))))).

Definition weightOK (p q r s t : Rect) :=
  andB (positiveI (vFirst p q r s t))
    (andB (positiveI (vSecond p q r s t))
    (andB (positiveI (dySmall p q s t))
    (andB (positiveI (dyLarge p q s t))
    (andB (positiveI (fineSmall p q s t))
    (positiveI (fineLarge p q s t)))))).

Definition negativeA (p q r s t : Rect) :=
  checkI (hi (productBox (vSecond p q r s t) (dyLarge p q s t)))
    (lo (productBox (vFirst p q r s t) (dySmall p q s t))).

Definition positiveRay (p q r s t : Rect) :=
  checkI (hi (productBox (vFirst p q r s t) (fineSmall p q s t)))
    (lo (productBox (vSecond p q r s t) (fineLarge p q s t))).

Definition passes (p q r s t : Rect) :=
  andB (turnsOK p q r s t)
    (andB (legsOK p q s t)
    (andB (weightOK p q r s t)
    (andB (negativeA p q r s t)
    (positiveRay p q r s t)))).

Definition before (b : Band) (k : Zed) :=
  iv (lo b) k.

Definition after (b : Band) (k : Zed) :=
  iv k (hi b).

Definition leftHalf (p : Rect) (k : Zed) :=
  rect (before (bx p) k) (byy p).

Definition rightHalf (p : Rect) (k : Zed) :=
  rect (after (bx p) k) (byy p).

Definition lowHalf (p : Rect) (k : Zed) :=
  rect (bx p) (before (byy p) k).

Definition highHalf (p : Rect) (k : Zed) :=
  rect (bx p) (after (byy p) k).

Lemma minor_law (p q r s t : XY K) :
    minor (diff p q) (diff p r) (diff p s) (diff p t) = lead p q r s t.
Proof.
  unfold minor,triple,xy,diff,lead,firstW,secondW,turn,dx,dy,x,y,pair.
  cbn [fst snd]. ring.
Qed.

Lemma pencil_law (p q r s t z : XY K) :
    conic p q r s t z = pencil p q r s t z.
Proof.
  unfold conic,pencil,evalQ,mix,lead,along,tailQ,linX,linY,turn,dk,diff,dx,dy,x,y,pair.
  cbn [fst snd]. ring.
Qed.

Lemma incidence_law (p q r s t : XY K) :
    conic p q r s t p = zero /\ conic p q r s t q = zero /\ conic p q r s t r = zero /\
    conic p q r s t s = zero /\ conic p q r s t t = zero.
Proof.
  rewrite !pencil_law. unfold pencil,firstW,secondW,turn,dx,dy. repeat split;ring.
Qed.

Lemma determinant_law (p q r s t : XY K) :
    fullDet p q r s t = areaProduct p q r s t.
Proof.
  unfold fullDet,areaProduct,detQ,mix,lead,along,tailQ,linX,linY,turn,dk,dx,dy.
  ring.
Qed.

(* Ordinary ordered-ring rules. The separate Reals bridge instantiates them. *)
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

Definition inBand (i:Band) (a:K) := inject (lo i)<=a /\ a<=inject (hi i).
Definition inside (p:Rect) (a:XY K) :=
  inBand (bx p) (x a) /\ inBand (byy p) (y a).

Lemma subtract_band {i j:Band} {a b:K} (p:inBand i a) (q:inBand j b) :
    inBand (minusBox i j) (a-b).
Proof.
  unfold inBand,minusBox,lo,hi,iv,subI in *. cbn [fst snd]. rewrite !cast_sub.
  destruct p as [p1 p2], q as [q1 q2]. split;apply sub_mono;assumption.
Qed.

Lemma positive_band {i:Band} {a:K} (p:inBand i a) (l:(0 < lo i)%Z) : zero < a.
Proof.
  pose proof (cast_lt _ _ l) as v. rewrite cast_zero in v. exact (lt_left _ _ _ v (proj1 p)).
Qed.

Lemma multiply_band {i j:Band} {a b:K} (p:inBand i a) (q:inBand j b)
    (h:(0<lo i)%Z) (g:(0<lo j)%Z) : inBand (productBox i j) (a*b).
Proof.
  pose proof (cast_lt _ _ h) as a0. rewrite cast_zero in a0.
  pose proof (cast_lt _ _ g) as b0. rewrite cast_zero in b0.
  unfold inBand,productBox,lo,hi,iv,mulI. cbn [fst snd]. rewrite !cast_mul.
  split.
  - exact (prod_mono _ _ _ _ (weak _ _ a0) (proj1 p) (weak _ _ b0) (proj1 q)).
  - exact (prod_mono _ _ _ _ (weak _ _ (positive_band p h)) (proj2 p)
            (weak _ _ (positive_band q g)) (proj2 q)).
Qed.

Lemma separate_band {i j:Band} {a b:K} (p:inBand i a) (q:inBand j b)
    (h:(hi i < lo j)%Z) : a < b.
Proof. exact (lt_right _ _ _ (proj2 p) (lt_left _ _ _ (cast_lt _ _ h) (proj1 q))). Qed.

Lemma x_band {p q:Rect} {a b:XY K} (ha:inside p a) (hb:inside q b) :
    inBand (boxX p q) (dx a b).
Proof. exact (subtract_band (proj1 hb) (proj1 ha)). Qed.
Lemma y_band {p q:Rect} {a b:XY K} (ha:inside p a) (hb:inside q b) :
    inBand (boxY p q) (dy a b).
Proof. exact (subtract_band (proj2 hb) (proj2 ha)). Qed.
Lemma k_band {p q:Rect} {a b:XY K} (ha:inside p a) (hb:inside q b) :
    inBand (boxK p q) (dk a b).
Proof. exact (subtract_band (x_band ha hb) (y_band ha hb)). Qed.

Lemma turn_band {p q r:Rect} {a b c:XY K} (ha:inside p a) (hb:inside q b) (hc:inside r c)
    (i:(0 < lo (boxX q r))%Z) (j:(0 < lo (boxY p q))%Z)
    (k:(0 < lo (boxX p q))%Z) (l:(0 < lo (boxY q r))%Z) :
    inBand (boxTurn p q r) (turn a b c).
Proof.
  exact (subtract_band (multiply_band (x_band hb hc) (y_band ha hb) i j)
    (multiply_band (x_band ha hb) (y_band hb hc) k l)).
Qed.

Lemma tilt_band {p q:Rect} {a b:XY K} (ha:inside p a) (hb:inside q b) :
    inBand (boxTilt p q) (tilt a b).
Proof. exact (subtract_band (k_band ha hb) (y_band ha hb)). Qed.

Definition ray (a b c:K) := a+a+a+a+(b+b)+c.
Lemma ray_law (p q r s t:XY K) :
    testRay p q r s t = ray (lead p q r s t) (mix p q r s t) (tailQ p q r s t).
Proof. unfold testRay,ray,mix,lead,along,tailQ,tilt,dk. ring. Qed.


Lemma step_band {p q:Rect} {a b:XY K} (ha:inside p a) (hb:inside q b) :
    inBand (boxStep p q) (rayStep a b).
Proof.
  replace (rayStep a b) with (dy a b - tilt a b - tilt a b) by (unfold rayStep;ring).
  exact (subtract_band (subtract_band (y_band ha hb) (tilt_band ha hb)) (tilt_band ha hb)).
Qed.

Definition fiveOf (z:K) := z+z+z+z+z.
Definition probe (a b c:K) := fiveOf (fiveOf a)+fiveOf (b+b)+(c+c+c+c).

Lemma probe_law (p q r s t:XY K) :
    probeQ p q r s t = probe (lead p q r s t) (mix p q r s t) (tailQ p q r s t).
Proof. unfold probeQ,probe,fiveOf,rayStep,mix,lead,along,tailQ,tilt,dk. ring. Qed.

Lemma toPos {i:Band} (h:positiveI i=true) : (0<lo i)%Z.
Proof. exact (proj1 (Z.ltb_lt _ _) h). Qed.

Lemma triangle_law {p q r:Rect} {a b c:XY K} (ha:inside p a) (hb:inside q b)
    (hc:inside r c) (h:readyT p q r=true) :
    inBand (boxTurn p q r) (turn a b c) /\ (0 < lo (boxTurn p q r))%Z.
Proof.
  unfold readyT,andB in h. repeat rewrite andb_true_iff in h.
  destruct h as [i [j [k [l m]]]].
  exact (conj (turn_band ha hb hc (toPos i) (toPos j) (toPos k) (toPos l)) (toPos m)).
Qed.

Lemma signs_law {a b c d e:Rect} {p q r s t:XY K}
    (h:passes a b c d e=true) (hp:inside a p) (hq:inside b q)
    (hr:inside c r) (hs:inside d s) (ht:inside e t) :
    lead p q r s t < zero /\ zero < probeQ p q r s t /\ zero < areaProduct p q r s t.
Proof.
  unfold passes,turnsOK,legsOK,weightOK,andB in h.
  repeat rewrite andb_true_iff in h.
  destruct h as [tr [lg [wt [l rr]]]].
  destruct tr as [hpqs [hpqt [hpst [hqst [hprt [hqrs [hpqr hrst]]]]]]].
  destruct lg as [a1 [a2 [a3 [a4 [a5 [a6 [a7 a8]]]]]]].
  destruct wt as [m1 [m2 [m3 [m4 [m5 m6]]]]].
  destruct (triangle_law hp hq hs hpqs) as [pqs cpqs].
  destruct (triangle_law hp hq ht hpqt) as [pqt cpqt].
  destruct (triangle_law hp hs ht hpst) as [pst cpst].
  destruct (triangle_law hq hs ht hqst) as [qst cqst].
  destruct (triangle_law hp hr ht hprt) as [prt cprt].
  destruct (triangle_law hq hr hs hqrs) as [qrs cqrs].
  destruct (triangle_law hp hq hr hpqr) as [pqr cpqr].
  destruct (triangle_law hr hs ht hrst) as [rst crst].
  pose proof (multiply_band prt qrs cprt cqrs) as u.
  pose proof (multiply_band pqr rst cpqr crst) as v.
  pose proof (multiply_band (y_band hp hq) (y_band hs ht) (toPos a1) (toPos a2)) as dyA.
  pose proof (multiply_band (y_band hp ht) (y_band hq hs) (toPos a3) (toPos a4)) as dyB.
  pose proof (multiply_band (step_band hp hq) (step_band hs ht) (toPos a5) (toPos a6)) as dkA.
  pose proof (multiply_band (step_band hp ht) (step_band hq hs) (toPos a7) (toPos a8)) as dkB.
  unfold negativeA,positiveRay,checkI in l,rr.
  apply Z.ltb_lt in l,rr.
  split.
  - exact (negative_sub _ _ (separate_band (multiply_band v dyB (toPos m2) (toPos m4))
             (multiply_band u dyA (toPos m1) (toPos m3)) l)).
  - split.
    + exact (positive_sub _ _ (separate_band (multiply_band u dkA (toPos m1) (toPos m5))
                (multiply_band v dkB (toPos m2) (toPos m6)) rr)).
    + pose proof (positive_band u (toPos m1)) as m. pose proof (positive_band v (toPos m2)) as n.
      pose proof (positive_mul _ _ m n) as f0.
      pose proof (positive_mul _ _ f0 (positive_band pqt cpqt)) as f1.
      pose proof (positive_mul _ _ f1 (positive_band pqs cpqs)) as f2.
      pose proof (positive_mul _ _ f2 (positive_band pst cpst)) as f3.
      pose proof (positive_mul _ _ f3 (positive_band qst cqst)) as f4.
      exact (positive_mul _ _ f4 (positive_sum _ _ m n)).
Qed.

Lemma opposite (a b c:K) (u:a<zero) (v:zero<probe a b c) : zero < deltaQ a b c.
Proof.
  pose proof (positive_mul _ _ (positive_neg _ u) v) as l.
  pose proof (square_nn (b+fiveOf a)) as k.
  assert (id:deltaQ a b c=(b+fiveOf a)*(b+fiveOf a)+(-a)*probe a b c).
  { unfold deltaQ,probe,fiveOf. ring. }
  rewrite id. exact (add_nn _ _ k l).
Qed.

Definition Certified (p q r s t:XY K) :=
  (conic p q r s t p = zero /\ conic p q r s t q = zero /\ conic p q r s t r = zero /\
   conic p q r s t s = zero /\ conic p q r s t t = zero) /\
  minor (diff p q) (diff p r) (diff p s) (diff p t) < zero /\
  zero < deltaQ (lead p q r s t) (mix p q r s t) (tailQ p q r s t) /\
  zero < fullDet p q r s t.


Theorem leaf_law {a b c d e:Rect} {p q r s t:XY K}
    (h:passes a b c d e=true) (hp:inside a p) (hq:inside b q)
    (hr:inside c r) (hs:inside d s) (ht:inside e t) :
    Certified p q r s t.
Proof.
  destruct (signs_law h hp hq hr hs ht) as [fa [fb g]].
  split. exact (incidence_law _ _ _ _ _). split. rewrite minor_law. exact fa.
  split.
  - apply opposite. exact fa. rewrite <-probe_law. exact fb.
  - rewrite determinant_law. exact g.
Qed.

Definition InsideScaled (g f:Zed) (u:K) :=
    inject (2*f-1)%Z <= inject (2*g)%Z*u /\ inject (2*g)%Z*u <= inject (2*f+1)%Z.

Hypothesis le_transitive : forall a b c,a<=b -> b<=c -> a<=c.
Hypothesis cast_le : forall a b,(a<=b)%Z -> inject a <= inject b.
Hypothesis cancel_pos : forall p a b,zero<p -> p*a<=p*b -> a<=b.

Theorem scale_band (g f c:Zed) (u:K) (pos:(0<g)%Z)
    (l:(2*g*(c-1) <= 2*f-1)%Z) (r:(2*f+1 <= 2*g*(c+1))%Z)
    (h:InsideScaled g f u) : inBand (unitBox c) u.
Proof.
  pose proof (cast_le _ _ l) as a. pose proof (cast_le _ _ r) as b.
  rewrite cast_mul in a. rewrite (cast_mul (2*g) (c+1)) in b.
  assert (p:zero < inject (2*g)%Z).
  { rewrite <-cast_zero. apply cast_lt. exact (Z.mul_pos_pos 2 g eq_refl pos). }
  split;apply (cancel_pos _ _ _ p).
  - exact (le_transitive _ _ _ a (proj1 h)).
  - exact (le_transitive _ _ _ (proj2 h) b).
Qed.

Definition yy (p:XY K) := y p*y p.
Definition cof (f g h:XY K -> K) (p q r:XY K) :=
  f p*(g q*h r - g r*h q) - f q*(g p*h r-g r*h p) + f r*(g p*h q-g q*h p).
Definition laplace (p q r s:XY K) (f g h k:XY K -> K) :=
  f p*cof g h k q r s - f q*cof g h k p r s +
  f r*cof g h k p q s - f s*cof g h k p q r.

Lemma vanish (p q r s:XY K) (f:XY K -> K)
    (h:f p=zero /\ f q=zero /\ f r=zero /\ f s=zero) (u v w:XY K -> K) :
    laplace p q r s f u v w=zero.
Proof.
  unfold laplace. destruct h as [h1 [h2 [h3 h4]]].
  rewrite h1,h2,h3,h4. ring.
Qed.

Hypothesis cancel_negative : forall m a,m<zero -> a*m=zero -> a=zero.

Lemma kernel_law (p q r s:XY K) (b c d e:K)
    (negative : minor p q r s < zero)
    (h:evalQ zero b c d e p=zero /\ evalQ zero b c d e q=zero /\
         evalQ zero b c d e r=zero /\ evalQ zero b c d e s=zero) :
    b=zero /\ c=zero /\ d=zero /\ e=zero.
Proof.
  pose proof (vanish p q r s (evalQ zero b c d e) h) as v.
  repeat split;apply (cancel_negative _ _ negative).
  - rewrite <- (v yy x y). unfold laplace,cof,minor,evalQ,triple,xy,yy. ring.
  - rewrite <- (v x xy y). unfold laplace,cof,minor,evalQ,triple,xy. ring.
  - rewrite <- (v xy yy y). unfold laplace,cof,minor,evalQ,triple,xy,yy. ring.
  - rewrite <- (v xy x yy). unfold laplace,cof,minor,evalQ,triple,xy,yy. ring.
Qed.

Theorem uniqueness_law (p q r s t:XY K) (a b c d e:K)
    (cert:Certified p q r s t)
    (h:evalQ a b c d e (diff p q)=zero /\ evalQ a b c d e (diff p r)=zero /\
         evalQ a b c d e (diff p s)=zero /\ evalQ a b c d e (diff p t)=zero) :
    lead p q r s t*b=a*mix p q r s t /\ lead p q r s t*c=a*tailQ p q r s t /\
    lead p q r s t*d=a*linX p q r s t /\ lead p q r s t*e=a*linY p q r s t.
Proof.
  pose (A:=lead p q r s t). pose (B:=mix p q r s t). pose (C:=tailQ p q r s t).
  pose (D:=linX p q r s t). pose (E:=linY p q r s t).
  assert (sub: forall z, evalQ a b c d e z=zero -> evalQ A B C D E z=zero ->
       evalQ zero (A*b-a*B) (A*c-a*C) (A*d-a*D) (A*e-a*E) z=zero).
  { intros z v w. replace (evalQ zero (A*b-a*B) (A*c-a*C) (A*d-a*D) (A*e-a*E) z)
    with (A*evalQ a b c d e z - a*evalQ A B C D E z) by (unfold evalQ;ring).
    rewrite v,w. ring. }
  destruct cert as [[_ [w1 [w2 [w3 w4]]]] [m _]]. destruct h as [u1 [u2 [u3 u4]]].
  destruct (kernel_law _ _ _ _ _ _ _ _ m (conj (sub _ u1 w1)
    (conj (sub _ u2 w2) (conj (sub _ u3 w3) (sub _ u4 w4))))) as [b0 [c0 [d0 e0]]].
  assert (zero_sub: forall k l,k-l=zero -> k=l).
  { intros k l eqn. replace k with (k-l+l) by ring. rewrite eqn. ring. }
  repeat split;apply zero_sub;assumption.
Qed.

Inductive Split : Type :=
| leaf : Split
| px : Zed -> Split -> Split -> Split
| py : Zed -> Split -> Split -> Split
| tx : Zed -> Split -> Split -> Split
| ty : Zed -> Split -> Split -> Split.

Fixpoint checkSplit (tree:Split) (a b c d e:Rect) : bool :=
  match tree with
  | leaf => passes a b c d e
  | px k l r =>
    andB (checkSplit l (leftHalf a k) b c d e)
         (checkSplit r (rightHalf a k) b c d e)
  | py k l r =>
    andB (checkSplit l (lowHalf a k) b c d e)
         (checkSplit r (highHalf a k) b c d e)
  | tx k l r =>
    andB (checkSplit l a b c d (leftHalf e k))
         (checkSplit r a b c d (rightHalf e k))
  | ty k l r =>
    andB (checkSplit l a b c d (lowHalf e k))
         (checkSplit r a b c d (highHalf e k))
  end.

Hypothesis total_order : forall a b : K,a<=b \/ b<=a.

Theorem cut_x_law {a:Rect} {p:XY K} (k:Zed) (h:inside a p) :
    inside (leftHalf a k) p \/ inside (rightHalf a k) p.
Proof.
  destruct h as [[i j] y0]. destruct (total_order (x p) (inject k)) as [l|r].
  - left. exact (conj (conj i l) y0).
  - right. exact (conj (conj r j) y0).
Qed.

Theorem cut_y_law {a:Rect} {p:XY K} (k:Zed) (h:inside a p) :
    inside (lowHalf a k) p \/ inside (highHalf a k) p.
Proof.
  destruct h as [x0 [i j]]. destruct (total_order (y p) (inject k)) as [l|r].
  - left. exact (conj x0 (conj i l)).
  - right. exact (conj x0 (conj r j)).
Qed.

Theorem cover_law {a b c d e:Rect} {p q r s t:XY K}
    (tree:Split) (ok:checkSplit tree a b c d e=true)
    (hp:inside a p) (hq:inside b q) (hr:inside c r) (hs:inside d s) (ht:inside e t) :
    Certified p q r s t.
Proof.
  revert a e ok hp ht. induction tree as [|k l L h H|k l L h H|k l L h H|k l L h H];intros a e ok hp ht.
  - exact (leaf_law ok hp hq hr hs ht).
  - cbn [checkSplit] in ok. apply andb_true_iff in ok as [i j].
    destruct (cut_x_law k hp) as [left0|right0].
    + exact (L _ _ i left0 ht).
    + exact (H _ _ j right0 ht).
  - cbn [checkSplit] in ok. apply andb_true_iff in ok as [i j].
    destruct (cut_y_law k hp) as [left0|right0].
    + exact (L _ _ i left0 ht).
    + exact (H _ _ j right0 ht).
  - cbn [checkSplit] in ok. apply andb_true_iff in ok as [i j].
    destruct (cut_x_law k ht) as [left0|right0].
    + exact (L _ _ i hp left0).
    + exact (H _ _ j hp right0).
  - cbn [checkSplit] in ok. apply andb_true_iff in ok as [i j].
    destruct (cut_y_law k ht) as [left0|right0].
    + exact (L _ _ i hp left0).
    + exact (H _ _ j hp right0).
Qed.

End Scalar.

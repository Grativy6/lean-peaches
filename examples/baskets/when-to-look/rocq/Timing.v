From Stdlib Require Import ZArith Ring Lia.
Require Import TimedGuard TimedReports.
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
Local Abbreviation X := (TimedGuard.x K).
Local Abbreviation Y := (TimedGuard.y K).



Definition Compatible (g i : Zed) (a : XY K) :=
  exists f j:Zed, reported g (trillion*rawX i)%Z (den i) f /\
    reported g (trillion*rawY i)%Z (den i) j /\
    Scaled g f (X a) /\ Scaled g j (Y a).

Definition Five (g : Zed) (p q r s t : XY K) :=
  Compatible g 0%Z p /\ Compatible g 125%Z q /\ Compatible g 444%Z r /\ Compatible g 828%Z s /\ Compatible g 1000%Z t.

Theorem containment_law (g i : Zed) (a : XY K) (center : XY Zed)
    (pos : (1<=g)%Z) (cal : reference i center) (h : Compatible g i a) :
    Boxed center a.
Proof.
  destruct h as [f [j [fx [jy [v w]]]]].
  destruct (band_law _ _ _ _ _ (proj1 cal) fx pos) as [a1 a2].
  destruct (band_law _ _ _ _ _ (proj2 cal) jy pos) as [b1 b2].
  pose proof (scale_band K zero times below smaller inject cast_lt cast_zero cast_mul
    le_transitive cast_le cancel_pos) as step.
  assert (gp:(0<g)%Z) by lia.
  exact (conj (step _ _ _ _ gp a1 a2 v) (step _ _ _ _ gp b1 b2 w)).
Qed.

Theorem refinement_law (g : Zed) (p q r s t : XY K) (pos : (1<=g)%Z)
    (h:Five g p q r s t) : Locus p q r s t.
Proof.
  destruct reference_law as [a [b [c [d e]]]].
  destruct h as [u [v [w [z k]]]].
  apply (guard_law K zero one plus times minus neg law below smaller inject
    add_nn lt_left lt_right weak sub_mono prod_mono positive_mul positive_sum
    positive_sub negative_sub square_nn positive_neg cast_lt cast_zero cast_sub cast_mul true).
  exact (conj (containment_law _ _ _ _ pos a u) (conj (containment_law _ _ _ _ pos b v)
    (conj (containment_law _ _ _ _ pos c w) (conj (containment_law _ _ _ _ pos d z)
      (containment_law _ _ _ _ pos e k))))).
Qed.

Theorem twelve_law (k:nat) (p q r s t:XY K)
    (h:Five (tenPow k) p q r s t) : Locus p q r s t.
Proof. exact (refinement_law _ _ _ _ _ _ (proj1 (decimal_law k)) h). Qed.


Theorem unique_report_law (n d f c:Z) (s:strictRound n d c)
    (w:reported 1%Z n d f) : f=c.
Proof.
  pose proof (band_law n d c f 1%Z s w ltac:(lia)) as bounds.
  unfold isBound,weakI,bothI in bounds. lia.
Qed.

Definition AtEleven (i:Zed) (a:XY K) :=
  exists f:XY Zed, reported 1%Z (100000000000*rawX i)%Z (den i) (zx f) /\
    reported 1%Z (100000000000*rawY i)%Z (den i) (zy f) /\ Boxed (twice f) a.

Theorem fixed_box_law (i:Zed) (a:XY K) (c:XY Zed)
    (near:bothI (strictRound (100000000000*rawX i)%Z (den i) (zx c))
                (strictRound (100000000000*rawY i)%Z (den i) (zy c))) :
    AtEleven i a <-> Boxed (twice c) a.
Proof.
  split.
  - intros [f [h [k b]]].
    pose proof (unique_report_law _ _ _ _ (proj1 near) h) as ex.
    pose proof (unique_report_law _ _ _ _ (proj2 near) k) as ey.
    assert (u:f=c).
    { destruct f,c. unfold zx,zy in ex,ey. cbn [fst snd] in ex,ey. congruence. }
    now rewrite <-u.
  - intro b. exists c. split.
    + unfold reported,weakI. rewrite Z.mul_1_l. exact (Z.lt_le_incl _ _ (proj1 near)).
    + split. unfold reported,weakI. rewrite Z.mul_1_l. exact (Z.lt_le_incl _ _ (proj2 near)).
      exact b.
Qed.

Definition Taken (i j k:Zed) (p q r s t:XY K) :=
    AtEleven 0%Z p /\ AtEleven i q /\ AtEleven j r /\ AtEleven k s /\ AtEleven 1000%Z t.

Theorem eleven_boxes_law (p q r s t:XY K) :
    Taken 125%Z 444%Z 828%Z p q r s t <-> inEnvelope K below inject false p q r s t.
Proof.
  destruct eleven_law as [a [b [c [d e]]]]. unfold Taken.
  rewrite (fixed_box_law _ _ _ a),(fixed_box_law _ _ _ b),(fixed_box_law _ _ _ c),
          (fixed_box_law _ _ _ d),(fixed_box_law _ _ _ e). reflexivity.
Qed.

Theorem eleven_fit_law (p q r s t:XY K) (h:Taken 125%Z 444%Z 828%Z p q r s t) :
    Locus p q r s t.
Proof.
  apply (guard_law K zero one plus times minus neg law below smaller inject
    add_nn lt_left lt_right weak sub_mono prod_mono positive_mul positive_sum
    positive_sub negative_sub square_nn positive_neg cast_lt cast_zero cast_sub cast_mul false).
  exact (proj1 (eleven_boxes_law _ _ _ _ _) h).
Qed.

Definition Forces (i j k:Zed) :=
  (0<i)%Z /\ (i<j)%Z /\ (j<k)%Z /\ (k<1000)%Z /\
  forall p q r s t:XY K, Taken i j k p q r s t -> Locus p q r s t.

Theorem schedule_exists_law : exists i j k:Zed, Forces i j k.
Proof.
  exists 125%Z,444%Z,828%Z.
  exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eleven_fit_law)))).
Qed.

Definition SharpAt (n:nat) :=
   ((n < 11)%nat /\ samePrint (tenPow n) /\ RivalsLaw) \/
   (n = 11%nat /\ ScheduleLaw /\ Forces 125%Z 444%Z 828%Z) \/
   ((12 <= n)%nat /\ exists k, n = (12+k)%nat /\ tenPow n = (trillion*tenPow k)%Z /\
     forall p q r s t : XY K, Five (tenPow k) p q r s t -> Locus p q r s t).

Theorem sharp_law (n:nat) : SharpAt n.
Proof.
  destruct (Nat.lt_ge_cases n 11) as [h|h].
  - left. exact (conj h (conj (coarse_law n h) rivals_law)).
  - right. destruct (Nat.eq_dec n 11) as [e|e].
    + left. exact (conj e (conj schedule_law
        (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eleven_fit_law)))))).
    + right. split. lia. exists (n-12)%nat.
      assert (u:n=(12+(n-12))%nat) by lia.
      split. exact u. split. rewrite <- (proj2 (decimal_law (n-12)%nat)),<-u. reflexivity.
      exact (twelve_law _).
Qed.
End Scalar.

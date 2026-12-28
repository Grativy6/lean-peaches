From Stdlib Require Import ZArith Ring Lia.
Require Import Guard Reports.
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



Definition Compatible (g i : Zed) (a : XY K) :=
  exists f j:Zed, reported g (trillion*rawX i)%Z (den i) f /\
    reported g (trillion*rawY i)%Z (den i) j /\
    Scaled g f (X a) /\ Scaled g j (Y a).

Definition Five (g : Zed) (p q r s t : XY K) :=
  Compatible g 0%Z p /\ Compatible g 1%Z q /\ Compatible g 2%Z r /\ Compatible g 3%Z s /\ Compatible g 4%Z t.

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
    positive_sub negative_sub square_nn positive_neg cast_lt cast_zero cast_sub cast_mul).
  exact (conj (containment_law _ _ _ _ pos a u) (conj (containment_law _ _ _ _ pos b v)
    (conj (containment_law _ _ _ _ pos c w) (conj (containment_law _ _ _ _ pos d z)
      (containment_law _ _ _ _ pos e k))))).
Qed.

Theorem twelve_law (k:nat) (p q r s t:XY K)
    (h:Five (tenPow k) p q r s t) : Locus p q r s t.
Proof. exact (refinement_law _ _ _ _ _ _ (proj1 (decimal_law k)) h). Qed.

Definition RivalPair := RivalsLaw.
Definition SharpAt (n:nat) :=
   ((n < 12)%nat /\ samePrint (tenPow n) /\ RivalPair) \/
   ((12 <= n)%nat /\ exists k, n = (12+k)%nat /\ tenPow n = (trillion*tenPow k)%Z /\
     forall p q r s t : XY K, Five (tenPow k) p q r s t -> Locus p q r s t).

Theorem sharp_law (n:nat) : SharpAt n.
Proof.
  destruct (Nat.lt_ge_cases n 12) as [h|h].
  - left. exact (conj h (conj (coarse_law n h) rivals_law)).
  - right. split. exact h. exists (n-12)%nat.
    assert (e:n=(12+(n-12))%nat) by lia.
    split. exact e. split. rewrite <- (proj2 (decimal_law (n-12)%nat)),<-e. reflexivity.
    exact (twelve_law _).
Qed.
End Scalar.

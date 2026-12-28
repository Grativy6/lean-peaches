From Stdlib Require Import ZArith Ring Lia.
Require Import TenGuard TenReports.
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


Hypothesis total_order : forall a b : K,a<=b \/ b<=a.
Local Abbreviation Scaled := (InsideScaled K times below inject).
Local Abbreviation Boxed := (inside K below inject).
Local Abbreviation Locus := (Certified K zero plus times minus smaller).
Local Abbreviation X := (TenGuard.x K).
Local Abbreviation Y := (TenGuard.y K).



Definition Compatible (g i : Zed) (a : XY K) :=
  exists f j:Zed, reported g (trillion*rawX i)%Z (den i) f /\
    reported g (trillion*rawY i)%Z (den i) j /\
    Scaled g f (X a) /\ Scaled g j (Y a).

Definition Five (g : Zed) (p q r s t : XY K) :=
  Compatible g 58%Z p /\ Compatible g 1724%Z q /\ Compatible g 5234%Z r /\ Compatible g 8281%Z s /\ Compatible g 9942%Z t.

Theorem containment_law (g i : Zed) (a : XY K) (center : XY Zed)
    (pos : (1<=g)%Z) (cal : reference i center) (h : Compatible g i a) :
    Boxed (fineBox center) a.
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
  apply (@cover_law K zero one plus times minus neg law below smaller inject
    add_nn lt_left lt_right weak sub_mono prod_mono positive_mul positive_sum
    positive_sub negative_sub square_nn positive_neg cast_lt cast_zero cast_sub cast_mul total_order
    (fineBox centerp) (fineBox centerq) (fineBox centerr) (fineBox centers) (fineBox centert)
    p q r s t leaf whole_law).
  - exact (containment_law _ _ _ _ pos a u).
  - exact (containment_law _ _ _ _ pos b v).
  - exact (containment_law _ _ _ _ pos c w).
  - exact (containment_law _ _ _ _ pos d z).
  - exact (containment_law _ _ _ _ pos e k).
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

Definition AtTen (i:Zed) (a:XY K) :=
  exists f:XY Zed, reported 1%Z (tenScale*rawX i)%Z (den i) (zx f) /\
    reported 1%Z (tenScale*rawY i)%Z (den i) (zy f) /\ Boxed (tenBox f) a.

Theorem fixed_box_law (i:Zed) (a:XY K) (c:XY Zed)
    (near:bothI (strictRound (tenScale*rawX i)%Z (den i) (zx c))
                (strictRound (tenScale*rawY i)%Z (den i) (zy c))) :
    AtTen i a <-> Boxed (tenBox c) a.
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

Definition Taken (i j k l m:Zed) (p q r s t:XY K) :=
    AtTen i p /\ AtTen j q /\ AtTen k r /\ AtTen l s /\ AtTen m t.

Definition Boxes (p q r s t:XY K) :=
  Boxed (tenBox readp) p /\ Boxed (tenBox readq) q /\ Boxed (tenBox readr) r /\
    Boxed (tenBox reads) s /\ Boxed (tenBox readt) t.

Theorem ten_boxes_law (p q r s t:XY K) :
    Taken 58%Z 1724%Z 5234%Z 8281%Z 9942%Z p q r s t <-> Boxes p q r s t.
Proof.
  destruct ten_law as [a [b [c [d e]]]]. unfold Taken.
  rewrite (fixed_box_law _ _ _ a),(fixed_box_law _ _ _ b),(fixed_box_law _ _ _ c),
          (fixed_box_law _ _ _ d),(fixed_box_law _ _ _ e). reflexivity.
Qed.

Theorem ten_fit_law (p q r s t:XY K) (h:Taken 58%Z 1724%Z 5234%Z 8281%Z 9942%Z p q r s t) :
    Locus p q r s t.
Proof.
  destruct (proj1 (ten_boxes_law _ _ _ _ _) h) as [a [b [c [d e]]]].
  apply (@cover_law K zero one plus times minus neg law below smaller inject
    add_nn lt_left lt_right weak sub_mono prod_mono positive_mul positive_sum
    positive_sub negative_sub square_nn positive_neg cast_lt cast_zero cast_sub cast_mul total_order
    (tenBox readp) (tenBox readq) (tenBox readr) (tenBox reads) (tenBox readt)
    p q r s t partition TenReports.leaf_law a b c d e).
Qed.

Definition Forces (i j k l m:Zed) :=
  (0<=i)%Z /\ (i<j)%Z /\ (j<k)%Z /\ (k<l)%Z /\ (l<m)%Z /\ (m<=10000)%Z /\
  forall p q r s t:XY K, Taken i j k l m p q r s t -> Locus p q r s t.

Theorem schedule_exists_law : exists i j k l m:Zed, Forces i j k l m.
Proof.
  exists 58%Z,1724%Z,5234%Z,8281%Z,9942%Z. unfold Forces.
  repeat first [exact ten_fit_law |split|lia].
Qed.

Definition FourCases (n:nat) :=
   ((n < 10)%nat /\ samePrint (tenPow n) /\ RivalsLaw) \/
   (n = 10%nat /\ ScheduleLaw /\ Forces 58%Z 1724%Z 5234%Z 8281%Z 9942%Z) \/
   (n = 11%nat /\ samePrint (tenPow n) /\ RivalsLaw) \/
   ((12 <= n)%nat /\ exists k, n = (12+k)%nat /\ tenPow n = (trillion*tenPow k)%Z /\
     forall p q r s t : XY K, Five (tenPow k) p q r s t -> Locus p q r s t).

Theorem precision_law (n:nat) : FourCases n.
Proof.
  destruct (Nat.lt_ge_cases n 10) as [h|h].
  - left. exact (conj h (conj (coarse_law n h) rivals_law)).
  - right. destruct (Nat.eq_dec n 10) as [e|e].
    + left. split. exact e. split. exact schedule_law. unfold Forces.
      repeat first [exact ten_fit_law |split|lia].
    + right. destruct (Nat.eq_dec n 11) as [v|v].
      * subst n. left. exact (conj eq_refl (conj reversal_law rivals_law)).
      * right. split. lia. exists (n-12)%nat.
        assert (u:n=(12+(n-12))%nat) by lia.
        split. exact u. split. rewrite <- (proj2 (decimal_law (n-12)%nat)),<-u. reflexivity.
        exact (twelve_law _).
Qed.
End Scalar.

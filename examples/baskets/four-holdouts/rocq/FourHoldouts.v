From Stdlib Require Import ZArith Ring Lia.
Require Import Guard Reports Precision TwoDials OneEllipse GridDuel.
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


Hypothesis cancel_zero : forall m u:K, m<zero -> u*m=zero -> u=zero.
Hypothesis apart : forall a b:K, a<>zero -> b<>zero -> a*b<>zero.
Hypothesis square_pos : forall x:K,x<>zero -> zero<x*x.
Hypothesis cancel_square : forall u v:K,zero<u*u*v -> zero<v.
Hypothesis pos_ne : forall a:K,zero<a -> a<>zero.

Hypothesis cast_add : forall a b, inject (a+b)%Z = inject a + inject b.
Hypothesis negprod : forall a b, a<=zero -> zero<=b -> a*b<=zero.
Hypothesis sum_lte : forall a b, a<zero -> b<=zero -> a+b<zero.
Hypothesis nonneg_diff : forall a b,a<=b -> zero<=b-a.
Hypothesis neg_pos : forall a,zero<a -> -a<zero.

Definition form (a b c d e f x y z : K) :=
  (a*x+b*y+d*z)*x+(c*y+e*z)*y+f*z*z.

Definition slopeX (a b d x y z w : K) :=
  (a+a)*x+b*(y+w)+d*z.

Definition slopeY (b c e x y z : K) :=
  (c+c)*y+b*x+e*z.

Definition remainderQ (a b c u v w : K) :=
  a*u*u + c*v*v + b*u*(w-v).

Theorem expand_law (a b c d e f x y z w u v : K) :
    form a b c d e f (x-u) (y+v) z = form a b c d e f x y z -
      slopeX a b d x y z w * u + slopeY b c e x y z * v + remainderQ a b c u v w.
Proof. unfold form,slopeX,slopeY,remainderQ. ring. Qed.

Theorem rectangle_law (a b c d e f x y z w u v : K)
    (ha : a<=zero) (hb : b<=zero) (hc : c<=zero)
    (hu : zero<=u) (hv : zero<=v) (hw : v<=w)
    (origin : form a b c d e f x y z < zero)
    (sx : zero < slopeX a b d x y z w) (sy : slopeY b c e x y z < zero) :
    form a b c d e f (x-u) (y+v) z < zero.
Proof.
  pose proof (negprod _ _ (negprod _ _ ha hu) hu) as m1.
  pose proof (negprod _ _ (negprod _ _ hc hv) hv) as m2.
  pose proof (negprod _ _ (negprod _ _ hb hu) (nonneg_diff _ _ hw)) as m3.
  pose proof (negprod _ _ (weak _ _ (neg_pos _ sx)) hu) as m4.
  pose proof (negprod _ _ (weak _ _ sy) hv) as m5.
  rewrite (expand_law _ _ _ _ _ _ _ _ _ w).
  replace (form a b c d e f x y z - slopeX a b d x y z w*u+slopeY b c e x y z*v+remainderQ a b c u v w)
    with (form a b c d e f x y z + (-slopeX a b d x y z w)*u+slopeY b c e x y z*v
            +a*u*u + c*v*v + b*u*(w-v)) by (unfold remainderQ;ring).
  repeat (apply sum_lte;[|assumption]). exact origin.
Qed.

Definition firstAt (i : Zed) (u v:K) :=
  form (inject ovalA) (inject ovalB) (inject ovalC) (inject ovalD) (inject ovalE) (inject ovalF)
    (inject (highX i)-u) (inject (lowY i)+v) (inject denom).

Theorem exclusion_law (i : Zed) (h : In i miss) (u v : K)
    (hu : zero<=u) (hv : zero<=v) (hw : v<=inject 2%Z) :
    firstAt i u v < zero.
Proof.
  destruct (bound_spec i h) as [e [hx hy]].
  pose proof (cast_lt _ _ e) as ce. pose proof (cast_lt _ _ hx) as cx. pose proof (cast_lt _ _ hy) as cy.
  rewrite cast_zero in ce,cx,cy.
  assert (ha : inject ovalA <= zero) by (rewrite <-cast_zero;apply cast_le;vm_compute;discriminate).
  assert (hb : inject ovalB <= zero) by (rewrite <-cast_zero;apply cast_le;vm_compute;discriminate).
  assert (hc : inject ovalC <= zero) by (rewrite <-cast_zero;apply cast_le;vm_compute;discriminate).
  apply (rectangle_law _ _ _ _ _ _ _ _ _ _ _ _ ha hb hc hu hv hw).
  - unfold gold,hom in ce. repeat first [rewrite cast_add in ce|rewrite cast_mul in ce]. exact ce.
  - unfold lowerGX in cx. repeat first [rewrite cast_add in cx|rewrite cast_mul in cx].
    unfold slopeX. replace (inject ovalA+inject ovalA) with (inject 2%Z * inject ovalA).
    + exact cx.
    + rewrite <-cast_add,<-cast_mul. f_equal.
  - unfold upperGY in cy. repeat first [rewrite cast_add in cy|rewrite cast_mul in cy].
    unfold slopeY. replace (inject ovalC+inject ovalC) with (inject 2%Z * inject ovalC).
    + exact cy.
    + rewrite <-cast_add,<-cast_mul. f_equal.
Qed.

Definition Clock (s : Ticks) := Anchors s /\ forall i, In i s -> In i grid.

Theorem full_grid_law : Clock grid.
Proof. split. exact (proj2 (proj2 (proj2 layout_law))). auto. Qed.

Definition Verdict (s : Ticks) (n : nat) :=
   ((n<12)%nat /\ Opposite /\ newProper /\ forall i, In i s -> aligned i /\ later (tenPow n) i) \/
   ((12<=n)%nat /\ exists k, n=(12+k)%nat /\ tenPow n=(trillion*tenPow k)%Z /\
    forall a b c d e f : K, Nonzero K zero a b c d e f ->
    Allowed K zero plus times below inject s (tenPow k) a b c d e f ->
    Proper K zero plus times minus smaller a b c d e f).

Theorem precision_law (s : Ticks) (p:Clock s) (n:nat) : Verdict s n.
Proof.
  destruct (Nat.lt_ge_cases n 12) as [hn|hn].
  - destruct (duel_law n hn) as [h [j k]]. left. split. exact hn.
    exact (conj h (conj j (fun i hi => k i (proj2 p i hi)))).
  - right. split. exact hn. exists (n-12)%nat.
    assert (e:n=(12+(n-12))%nat) by lia.
    split. exact e. split. rewrite <- (proj2 (decimal_law (n-12)%nat)),<-e. reflexivity.
    exact (OneEllipse.forces_law K zero one plus times minus neg law below smaller inject
      add_nn lt_left lt_right weak sub_mono prod_mono positive_mul positive_sum positive_sub negative_sub
      square_nn positive_neg cast_lt cast_zero cast_sub cast_mul le_transitive cast_le cancel_pos
      cancel_zero apart square_pos cancel_square pos_ne s (proj1 p) (n-12)%nat).
Qed.
End Scalar.

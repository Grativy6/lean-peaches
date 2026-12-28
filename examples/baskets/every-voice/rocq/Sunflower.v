From Stdlib Require Import NArith Bool List PeanoNat Lia.
Require Import Layouts ThreeMarks PrivateLabels Petals.
Import ListNotations.
Open Scope N_scope.



Definition Flower (xs:list N) (d:nat) :=
  exists core, weight core=d /\ (forall x,In x xs -> subset core x=true) /\
    forall x y,In x xs -> In y xs -> x<>y -> N.land x y=core.

Theorem bit_eq_law (m i:N) : subset (2^i) m=N.testbit m i.
Proof.
  assert (h:subset (2^i) m=true <-> N.testbit m i=true).
  { split.
    - intro e. exact (bit_law _ _ _ e (N.pow2_bits_true i)).
    - intro t. unfold subset. apply N.eqb_eq. apply N.bits_inj. intros j.
      rewrite N.land_spec. destruct (N.eq_dec i j) as [eq|ne].
      + subst j. rewrite N.pow2_bits_true,t. reflexivity.
      + rewrite (N.pow2_bits_false i j ne). reflexivity. }
  destruct (subset (2^i) m),(N.testbit m i);intuition congruence.
Qed.

Theorem cardinal_law (x y:N) :
    (weight (N.lor x y)+weight (N.land x y)=weight x+weight y)%nat.
Proof.
  set (num:=fun s:N=>fun m:N=> if subset s m then 1%nat else 0%nat).
  assert (f:forall i:N, (num (2^i)%N (N.lor x y)+num (2^i)%N (N.land x y)=num (2^i)%N x+num (2^i)%N y)%nat).
  { intros i. unfold num. rewrite !bit_eq_law,N.land_spec,N.lor_spec.
    destruct (N.testbit x i),(N.testbit y i);reflexivity. }
  assert (add:forall a b c d e g h j:nat,
    (a+b=c+d -> e+g=h+j -> (a+e)+(b+g)=(c+h)+(d+j))%nat) by (intros;lia).
  exact (add _ _ _ _ _ _ _ _ (add _ _ _ _ _ _ _ _ (add _ _ _ _ _ _ _ _ (add _ _ _ _ _ _ _ _ (add _ _ _ _ _ _ _ _ (add _ _ _ _ _ _ _ _ (add _ _ _ _ _ _ _ _ (add _ _ _ _ _ _ _ _ (add _ _ _ _ _ _ _ _ (add _ _ _ _ _ _ _ _ (f 0%N) (f 1%N)) (f 2%N)) (f 3%N)) (f 4%N)) (f 5%N)) (f 6%N)) (f 7%N)) (f 8%N)) (f 9%N)) (f 10%N)).
Qed.

Theorem shrink_law (x y:N) (h:subset x y=true) : x<=y.
Proof.
  unfold subset in h. apply N.eqb_eq in h. rewrite <-h at 1. apply N.land_le_r.
Qed.

Theorem equal_law (x y:N) (small:y<2048) (inside:subset x y=true) (big:(weight y<=weight x)%nat) :
    x=y.
Proof.
  destruct (N.eq_dec x y) as [e|e]. exact e.
  pose proof (grow_law _ _ (N.le_lt_trans _ _ _ (shrink_law _ _ inside) small) small inside e). lia.
Qed.

Theorem same_law (x y core:N) (d:nat) (lo:x<2048) (hi:y<2048) (diff:x<>y)
    (cx:subset core x=true) (cy:subset core y=true)
    (wx:weight x=(d+1)%nat) (wy:weight y=(d+1)%nat) (wc:weight core=d) : N.land x y=core.
Proof.
  pose proof (meet_law x y) as mx.
  assert (my:subset (N.land x y) y=true) by (rewrite N.land_comm;apply meet_law).
  assert (s:N.land x y<2048) by (exact (N.le_lt_trans _ _ _ (N.land_le_l _ _) lo)).
  assert (c:subset core (N.land x y)=true).
  { unfold subset in *. apply N.eqb_eq in cx. rewrite N.land_assoc,cx. exact cy. }
  symmetry. apply (equal_law _ _ s c).
  destruct (Nat.le_gt_cases (weight (N.land x y)) d) as [g|g]. lia.
  pose proof (equal_law _ _ lo mx (ltac:(lia))) as e. pose proof (equal_law _ _ hi my (ltac:(lia))) as f.
  congruence.
Qed.

Theorem flower_law (xs:list N) (q:nat) (b:Bounded xs) (m:Matters (pool xs) xs)
    (two:(2<=length xs)%nat) (sizes:forall x,In x xs -> weight x=(q+1)%nat)
    (cost:weight (pool xs)=(length xs+q)%nat) : Flower xs q.
Proof.
  destruct xs as [|x xs]. cbn in two. lia.
  set (core:=N.land x (pool xs)).
  pose proof (PrivateLabels.bounded_law _ b) as top.
  assert (under:subset core (pool (x::xs))=true)
    by (exact (trans_law _ _ _ (meet_law _ _) (left_law x _))).
  assert (stay:forall ys,In ys (drops (x::xs)) -> subset core (pool ys)=true).
  { intros ys [eq|u].
    - subst ys. unfold core. rewrite N.land_comm. apply meet_law.
    - apply in_map_iff in u. destruct u as [t [j _]]. subst ys.
      exact (trans_law _ _ _ (meet_law _ _) (left_law x _)). }
  pose proof (shared_law _ b m (q+1)%nat sizes (ltac:(lia)) core under stay) as all.
  pose proof (sizes x (or_introl eq_refl)) as sx.
  assert (tail:Bounded xs) by (intros a h;apply b;right;assumption).
  pose proof (PrivateLabels.bounded_law xs tail) as ut.
  assert (proper:pool xs<>pool (x::xs)).
  { intro eq. apply (m xs (or_introl eq_refl)). unfold view. rewrite eq. reflexivity. }
  pose proof (grow_law _ _ ut top (right_law _ _) proper) as st.
  assert (wid:forall a,In a xs -> (q+1<=weight (N.land a (pool (x::xs))))%nat).
  { intros a i. assert (j:In a (x::xs)) by (right;assumption).
    rewrite (row_view_law _ _ j),(sizes a j). lia. }
  assert (ne:xs<>nil) by (intros e;subst xs;cbn in two;lia).
  pose proof (price_law _ _ _ top (tail_law _ _ _ m) ne wid) as lower.
  assert (eq:view (pool (x::xs)) xs=pool xs) by (apply N.eqb_eq;apply right_law).
  rewrite eq in lower.
  assert (card:(weight (pool (x::xs))+weight core=weight x+weight (pool xs))%nat) by (exact (cardinal_law x (pool xs))).
  assert (wc:weight core=q) by (cbn [length] in cost;lia).
  exists core. split. exact wc. split. exact all.
  intros a c ia ic neq. exact (same_law _ _ _ _ (b _ ia) (b _ ic) neq (all _ ia) (all _ ic) (sizes _ ia) (sizes _ ic) wc).
Qed.

Theorem common_law (xs:list N) (q:nat) (b:Bounded xs)
    (sizes:forall x, In x xs -> weight x=(q+1)%nat)
    (core:N) (wc:weight core=q) (inside:forall x, In x xs -> subset core x=true) :
    (weight (pool xs)<=length xs+q)%nat.
Proof.
  induction xs as [|x xs ih].
  - assert (z:weight (pool [])=0%nat) by reflexivity. lia.
  - pose proof (sizes x (or_introl eq_refl)) as sx.
    destruct xs as [|y ys].
    + cbn [pool length]. rewrite N.lor_0_r. lia.
    + assert (tail:forall a,In a (y::ys)->In a (x::y::ys)) by (intros;right;assumption).
      pose proof (ih (fun a h=>b a (tail a h)) (fun a h=>sizes a (tail a h)) (fun a h=>inside a (tail a h))) as upper.
      pose proof (inside x (or_introl eq_refl)) as cx.
      pose proof (trans_law _ _ _ (inside y (or_intror (or_introl eq_refl))) (row_law y (y::ys) (or_introl eq_refl))) as cy.
      assert (s:subset core (N.land x (pool (y::ys)))=true).
      { unfold subset in *. apply N.eqb_eq in cx. rewrite N.land_assoc,cx. exact cy. }
      assert (small:N.land x (pool (y::ys))<2048) by (exact (N.le_lt_trans _ _ _ (N.land_le_l _ _) (b x (or_introl eq_refl)))).
      assert (lower:(q<=weight (N.land x (pool (y::ys))))%nat).
      { destruct (N.eq_dec core (N.land x (pool (y::ys)))) as [e|e].
        - rewrite <-e,wc. lia.
        - pose proof (grow_law _ _ (N.le_lt_trans _ _ _ (shrink_law _ _ s) small) small s e). lia. }
      pose proof (cardinal_law x (pool (y::ys))) as g.
      change (weight (N.lor x (pool (y::ys)))<=S (length (y::ys))+q)%nat. lia.
Qed.

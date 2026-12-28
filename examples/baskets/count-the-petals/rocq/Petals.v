From Stdlib Require Import NArith Bool List PeanoNat Lia.
Require Import Layouts ThreeMarks PrivateLabels.
Import ListNotations.
Open Scope N_scope.



(* If one row is kept throughout, count strict increases supplied by the others. *)
Definition Other (k a:N) (xs:list N) :=
  forall ys,In ys (drops xs) -> view k (a::ys) <> view k (a::xs).

Theorem swap_law (k a b:N) (xs:list N) : view k (a::b::xs)=view k (b::a::xs).
Proof.
  unfold view. cbn [pool]. rewrite N.lor_assoc,(N.lor_comm a b),<-N.lor_assoc. reflexivity.
Qed.

Theorem anchored_law (k a:N) (xs:list N) (small:k<2048) (h:Other k a xs) :
    (length xs + weight (N.land a k) <= weight (view k (a::xs)))%nat.
Proof.
  induction xs as [|b xs ih].
  - unfold view. cbn [pool length]. rewrite N.lor_0_r. lia.
  - assert (ht:Other k a xs).
    { intros ys i eq. apply (h (b::ys)). right. exact (in_map (cons b) _ _ i).
      rewrite swap_law,(swap_law k a b xs). unfold view in *.
      change (N.land (N.lor b (pool (a::ys))) k=N.land (N.lor b (pool (a::xs))) k).
      rewrite !N.land_lor_distr_l,eq. reflexivity. }
    assert (add:(weight (view k (a::xs))<weight (view k (a::b::xs)))%nat).
    { pose proof (h xs (or_introl eq_refl)) as d.
      rewrite (swap_law k a b xs) in d |- *. apply grow_law.
      - exact (N.le_lt_trans _ k _ (N.land_le_r _ _) small).
      - exact (N.le_lt_trans _ k _ (N.land_le_r _ _) small).
      - change (subset (N.land (pool (a::xs)) k) (N.land (N.lor b (pool (a::xs))) k)=true).
        rewrite N.land_lor_distr_l. apply right_law.
      - exact d. }
    specialize (ih ht). cbn [length]. lia.
Qed.

Theorem anchor_law (k a:N) (xs:list N) (small:k<2048) (h:Matters k xs) (i:In a xs) :
    (length xs + weight (N.land a k) <= weight (view k xs)+1)%nat.
Proof.
  induction xs as [|b xs ih]. contradiction.
  destruct i as [t|j].
  - subst b. assert (aux:Other k a xs).
    { intros ys u. apply h. right. exact (in_map (cons a) _ _ u). }
    pose proof (anchored_law _ _ _ small aux). cbn [length]. lia.
  - specialize (ih (tail_law _ _ _ h) j). pose proof (step_law _ _ _ small h).
    cbn [length]. lia.
Qed.

Theorem meet_law (p q:N) : subset (N.land p q) p=true.
Proof.
  unfold subset. apply N.eqb_eq.
  rewrite (N.land_comm (N.land p q)),N.land_assoc,N.land_diag. reflexivity.
Qed.

Theorem restore_law (p q x y:N) (h:subset y p=true) (r:subset q y=true)
    (e:N.land y (N.lor (N.lxor p q) x)=N.land p (N.lor (N.lxor p q) x)) : y=p.
Proof.
  apply N.bits_inj. intros i.
  pose proof (bit_law _ _ i h) as l. pose proof (bit_law _ _ i r) as m.
  apply (f_equal (fun d=>N.testbit d i)) in e. cbv beta in e.
  rewrite !N.land_spec,!N.lor_spec,!N.lxor_spec in e.
  destruct (N.testbit p i),(N.testbit q i),(N.testbit y i);cbn in *;intuition congruence.
Qed.

Theorem contained_law (p q x:N) (h:subset q p=true)
    (t:N.land p (N.lor (N.lxor p q) x)=p) : subset q x=true.
Proof.
  unfold subset. apply N.eqb_eq. apply N.bits_inj. intros i.
  pose proof (bit_law _ _ i h) as l. apply (f_equal (fun d=>N.testbit d i)) in t. cbv beta in t.
  rewrite N.land_spec,N.lor_spec,N.lxor_spec in t. rewrite N.land_spec.
  destruct (N.testbit p i),(N.testbit q i),(N.testbit x i);cbn in *;intuition congruence.
Qed.

Theorem shared_law (xs:list N) (b:Bounded xs) (m:Matters (pool xs) xs)
    (d:nat) (sizes:forall x,In x xs->weight x=d) (cost:(weight (pool xs)+1=length xs+d)%nat)
    (q:N) (under:subset q (pool xs)=true) (stay:forall ys,In ys (drops xs)->subset q (pool ys)=true) :
    forall x,In x xs->subset q x=true.
Proof.
  intros x i. set (p:=pool xs). set (k:=N.lor (N.lxor p q) x).
  pose proof (PrivateLabels.bounded_law _ b) as sm.
  assert (sq:q<2048).
  { unfold subset in under. apply N.eqb_eq in under. rewrite <-under at 1.
    exact (N.le_lt_trans _ _ _ (N.land_le_r _ _) sm). }
  assert (sk:k<2048).
  { apply cap_law. assert (le:N.lxor p q<=N.lor p q).
    { assert (g:N.land (N.lxor p q) (N.lor p q)=N.lxor p q).
      { apply N.bits_inj. intros j. rewrite N.land_spec,N.lor_spec,N.lxor_spec.
        destruct (N.testbit p j),(N.testbit q j);reflexivity. }
      rewrite <-g at 1. apply N.land_le_r. }
    exact (N.le_lt_trans _ _ _ le (cap_law _ _ sm sq)). exact (b x i). }
  assert (mh:Matters k xs).
  { intros ys j eq. pose proof (restore_law p q x (pool ys) (monotone_law _ _ (sub_law _ _ j)) (stay _ j) eq) as r.
    apply (m _ j). unfold view. rewrite r. reflexivity. }
  pose proof (anchor_law k x xs sk mh i) as bound.
  assert (z:N.land x k=x) by (apply N.eqb_eq;apply right_law).
  rewrite z,(sizes x i),<-cost in bound.
  assert (full:view k xs=pool xs).
  { destruct (N.eq_dec (view k xs) (pool xs)) as [e|ne]. exact e.
    pose proof (grow_law (view k xs) (pool xs) (N.le_lt_trans _ _ _ (N.land_le_r _ _) sk)
      sm (meet_law _ _) ne). lia. }
  exact (contained_law _ _ _ under full).
Qed.

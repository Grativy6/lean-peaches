From Stdlib Require Import Arith PeanoNat ZArith Lia List.
Require Import RateSteps CountGate ClaimOnce.
Require RowScale Hundredths.
Open Scope Z_scope.

Definition allowed k n := head (Z.of_nat k)<=level n /\
    paid k n (cost (Z.of_nat k) (level n)).
Definition rare k n := head (Z.of_nat k)<=level n /\
    paid k n (offer 31 (Z.of_nat k) (level n)).
Definition miss k n := allowed k n /\ ~ hit n k.

Lemma budget k u (h:16<=k) (l:head k<=u) :
    0<=cost k u /\ (8*k+17)*u<=10*cost k u /\ cost k u<=offer 31 k u.
Proof.
  destruct (nonnegative k h) as [a b].
  assert (p:0<=(8*k+17)*u) by nia.
  assert (q:debit k u<=10*cost k u).
  { unfold cost. set (x:=debit k u).
    pose proof (Z.div_mod (x+9) 10 ltac:(lia)).
    pose proof (Z.mod_pos_bound (x+9) 10 ltac:(lia)). lia. }
  unfold debit in q. split;[lia|split;[lia|]].
  apply (proj2 (cost_iff k 31 h));[apply (proj2 (proj1 (rate k h)))|exact l].
Qed.

Lemma from31 k n (p:(16<=k)%nat) (r:rare k n) : allowed k n.
Proof.
  destruct r as [h d]. split;[exact h|].
  destruct (budget (Z.of_nat k) (level n) ltac:(lia) h) as [a [_ b]].
  eapply paid_less;[|exact d]. split;assumption.
Qed.

Lemma hit_paid k n (p:(16<=k)%nat) (r:head (Z.of_nat k)<=level n)
    (h:hit n k) : rare k n.
Proof.
  destruct h as [lt [b power]]. change (RowScale.ways n k=2^b)%nat in power.
  destruct (nonnegative (Z.of_nat k) ltac:(lia)) as [big _].
  assert (size:(k+1<=Nat.log2 n)%nat) by (unfold level in r;lia).
  pose proof (has_size k k n b power
    ltac:(pose proof (Nat.pow_gt_lin_r 2 k ltac:(lia));lia) size ltac:(lia)) as height.
  apply Nat2Z.inj_le in height. rewrite Nat2Z.inj_mul in height.
  rewrite !Nat2Z.inj_sub in height by lia.
  split;[assumption|].
  eapply paid_less with (b:=Z.of_nat b).
  - replace (Z.of_nat 1) with 1 in height by reflexivity.
    fold (level n) in height. unfold offer.
    split.
    + apply Z.div_pos;nia.
    + assert (q:31*(Z.of_nat k*level n)<=32*Z.of_nat b) by nia.
      set (z:=31*(Z.of_nat k*level n)) in *.
      pose proof (Z.mul_div_le (z+31) 32 ltac:(lia)). lia.
  - apply payment. rewrite power. apply Nat.divide_refl.
Qed.

Definition labels k b :=
  exists (codes:list nat) (tag:nat->nat), (length codes<=b)%nat /\
  (forall x, allowed k x -> In (tag x) codes) /\
  forall x y, allowed k x -> allowed k y -> (x<y)%nat -> tag x=tag y ->
    exists a, 0<=a /\ (8*Z.of_nat k+17)*level x<=10*a /\
      (2^a | Z.of_nat y-Z.of_nat x).

Definition values k :=
  forall x y, (0<x<y)%nat -> head (Z.of_nat k)<=level x ->
    forall t, 2<=t -> exists H,
    0<=H /\ 3*(4*Z.of_nat k*t)+H+2<=t*level x /\
    evaluation k x y (6*t) (4*Z.of_nat k*t) H t.
Definition dataAt k b := labels k b /\ values k.

Lemma scale u v (p:0<u) (q:145*u<=10*v) :
  exists t, 2<=t /\ 5*(t*u)<=v /\ 2*(v+1)<=15*(t*u).
Proof.
  set (t:=v/(5*u)).
  assert (a:2<=t) by (apply Z.div_le_lower_bound;lia).
  pose proof (Z.mul_div_le v (5*u) ltac:(lia)).
  pose proof (Z.div_mod v (5*u) ltac:(lia)).
  pose proof (Z.mod_pos_bound v (5*u) ltac:(lia)).
  exists t. unfold t in *. repeat split;nia.
Qed.

Lemma affordable k u v t a H (p:16<=k) (large:head k<=v)
    (tall:2<=t) (low:5*(t*u)<=v) (high:2*(v+1)<=15*(t*u))
    (pay:3*(4*k*t)+H+2<=t*u)
    (saved:(8*k+17)*u<=10*a) :
    Hundredths.bill u v (4*k*t) H<=cost k v /\
    Hundredths.bill u v (4*k*t) H<=a*Z.max 0 (6*t-t).
Proof.
  pose proof (proj1 (proj2 (budget k v p large))) as d.
  unfold Hundredths.bill.
  assert (cap:2*(4*k*t*(u+3)+H+(v+1)+1)<=(8*k+17)*(t*u)) by nia.
  split.
  - pose proof (Z.mul_le_mono_nonneg_l _ _ (8*k+17) ltac:(lia) low). nia.
  - rewrite Z.max_r by lia.
    pose proof (Z.mul_le_mono_nonneg_l _ _ t ltac:(lia) saved). nia.
Qed.

Lemma ordered k x y (p:(16<=k)%nat) (samples:values k)
    (hx:allowed k x) (hy:allowed k y) (xy:(x<y)%nat)
    (near:exists a, 0<=a /\ (8*Z.of_nat k+17)*level x<=10*a /\
      (2^a | Z.of_nat y-Z.of_nat x)) : False.
Proof.
  destruct hx as [lx _]. destruct hy as [ly deep]. destruct near as [a [pa [save eq]]].
  pose proof (jump x y a xy eq) as upper.
  pose proof (proj1 (nonnegative (Z.of_nat k) ltac:(lia))) as pos.
  assert (u:0<level x) by lia.
  assert (xx:(0<x)%nat) by
    (destruct x;[change (0<0) in u;lia|lia]).
  destruct (scale (level x) (level y) u ltac:(nia)) as [t [big [low high]]].
  destruct (samples x y ltac:(lia) lx t big) as [H [_ [cap test]]].
  destruct (affordable (Z.of_nat k) _ _ _ _ H ltac:(lia) ly big low high cap save) as [a1 a2].
  eapply impossible; eassumption.
Qed.

Open Scope nat_scope.
Definition small (P:nat->Prop) b :=
  forall xs:list nat, NoDup xs -> (forall n,In n xs->P n) -> length xs<=b.

Theorem seating k b (p:16<=k) (obs:dataAt k b) : small (allowed k) b.
Proof.
  destruct obs as [[codes [tag [size [within near]]]] samples].
  assert (inj:forall x y,allowed k x->allowed k y->tag x=tag y->x=y).
  { intros x y hx hy same. destruct (Nat.lt_trichotomy x y) as [l|[e|r]].
    - exact (False_ind _ (ordered _ _ _ p samples hx hy l (near _ _ hx hy l same))).
    - exact e.
    - exact (False_ind _ (ordered _ _ _ p samples hy hx r (near _ _ hy hx r (eq_sym same)))). }
  intros xs nd ok.
  assert (distinct:NoDup (map tag xs)).
  { clear size near samples within. induction nd as [|x xs fresh prev ih].
    - constructor.
    - simpl. constructor.
      + intro m. apply in_map_iff in m. destruct m as [y [e inc]].
        assert (eq:y=x) by (apply inj;[apply ok;simpl;auto|apply ok;simpl;auto|exact e]).
        subst y;tauto.
      + apply ih. intros n i. apply ok. simpl;auto. }
  rewrite <-(length_map tag xs).
  eapply Nat.le_trans;[apply NoDup_incl_length;[exact distinct|]|exact size].
  intros v m. apply in_map_iff in m. destruct m as [x [<- inc]]. apply within,ok;assumption.
Qed.

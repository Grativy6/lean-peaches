(* Read a polynomial at an ordinary row plus 2^a.
   A local order at a nonroot and an order along a tail of hits
   are charged to the degree separately. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import NaturalOrder FirstSlope PolynomialRows SplitRows HighFactors SmallSlot.
Require RowScale PairCut.
Open Scope Z_scope.

Definition late k (P:Z->Prop) :=
    exists M,forall n,(M<=n)%nat -> RowScale.hit n k -> P (Z.of_nat n).
Definition endless k := forall M,exists n,(M<=n)%nat /\ RowScale.hit n k.
Definition regular k q :=
    forall a,(q<=a)%nat -> late k (fun z=>~(bits (a+q)|poly k (z+bits a))).
Definition stream k (m:nat) (f:curve) :=
    exists C,forall a,(C<=a)%nat ->
       late k (fun z=>(bits (a*m-C)|f (z+bits a))).
Definition fixed x (s:nat) (f:curve) :=
    exists C,forall a,(C<=a)%nat -> (bits (a*s-C)|f (x+bits a)).

Lemma regular_of_visible k t q : (0<k)%nat -> tangent (poly k) t ->
    (forall n,(q<=n)%nat -> RowScale.hit n k -> ~(bits q|t (Z.of_nat n))) ->
    regular k q.
Proof.
  intros K T H a Q.
  destruct (deep_factor k k _ K (base k) (self k) (a+q)) as [m M].
  exists (Nat.max m q);intros n N F.
  exact (short_step _ _ _ _ _ T (H n ltac:(lia) F) Q (M n ltac:(lia) F)).
Qed.

Lemma fixed_zero x s f d : (0<s)%nat -> within d f -> fixed x s f -> f x=0.
Proof.
  intros S0 D [c A].
  destruct (Z.eq_dec (f x) 0) as [E|E];[assumption|].
  set (r:=S (depth (f x))). set (a:=(r+c)%nat).
  specialize (A a ltac:(unfold a;lia)).
  assert (U:(bits r|f x)).
  { replace (f x) with (f (x+bits a)-(f (x+bits a)-f x)) by ring.
    apply Z.divide_sub_r.
    - eapply lower;[|exact A]. unfold a;nia.
    - eapply lower;[|exact (stable _ _ _ _ D)]. unfold a;lia. }
  apply (high_dvd _ _ E) in U;unfold r in U;lia.
Qed.
Lemma fixed_degree x s f d : degree d f -> fixed x s f -> (s<=d)%nat.
Proof.
  revert s f;induction d;intros s f [b [B F]] T.
  - destruct s;[lia|]. pose proof (fixed_zero x (S s) f O ltac:(lia) (ex_intro _ b F) T).
    rewrite (F x) in H;lia.
  - destruct s;[lia|].
    pose proof (fixed_zero x (S s) f (S d) ltac:(lia) (ex_intro _ b F) T) as Z0.
    destruct (peel _ _ _ x F) as [g [G P]].
    apply le_n_S. apply (IHd s g (ex_intro _ b (conj B G))).
    destruct T as [c C]. exists c;intros a A.
    destruct (le_dec (a*s) c) as [L|L].
    + replace (a*s-c)%nat with O by lia;apply Z.divide_1_l.
    + specialize (C a A). specialize (P (x+bits a)). rewrite Z0 in P.
      replace (x+bits a-x) with (bits a) in P by ring.
      rewrite Z.sub_0_r in P. rewrite P in C.
      replace (a*S s-c)%nat with (a+(a*s-c))%nat in C by nia.
      rewrite concat in C. apply Z.mul_divide_cancel_l in C;[exact C|apply nonzero].
Qed.

Lemma deeper k m f d : (0<m)%nat -> endless k -> within d f ->
    stream k m f -> valued k f.
Proof.
  intros M E D [c A] r.
  set (a:=(c+r)%nat). destruct (A a ltac:(unfold a;lia)) as [n N].
  destruct (E (Nat.max n r)) as [j [J F]].
  specialize (N j ltac:(lia) F).
  exists j;split;[lia|]. split;[assumption|].
  set (x:=Z.of_nat j) in *.
  replace (f x) with (f (x+bits a)-(f (x+bits a)-f x)) by ring.
  apply Z.divide_sub_r.
  - eapply lower;[|exact N]. unfold a;nia.
  - eapply lower;[|exact (stable _ _ _ _ D)]. unfold a;lia.
Qed.

Lemma never_large x f d : within d f -> f x<>0 ->
    forall a,(depth (f x)<a)%nat -> ~(bits (S (depth (f x))) | f (x+bits a)).
Proof.
  intros D X a A H.
  assert (T:(bits (S (depth (f x)))|f x)).
  { replace (f x) with (f (x+bits a)-(f (x+bits a)-f x)) at 2 by ring.
    apply Z.divide_sub_r;[exact H|].
    eapply lower;[exact A|exact (stable _ _ _ _ D)]. }
  apply (high_dvd _ _ X) in T;lia.
Qed.

Lemma fixed_quotient k s f g x u :
   poly k x<>0 -> (forall t,u*f t=poly k t*g t) ->
   fixed x s f -> fixed x s g.
Proof.
  intros X H [c A].
  set (q:=S (depth (poly k x))).
  exists (c+q)%nat;intros a L.
  destruct (le_dec (a*s) (c+q)) as [B|B].
  { replace (a*s-(c+q))%nat with O by lia;apply Z.divide_1_l. }
  destruct (base k) as [b [_ G]].
  pose proof (never_large x (poly k) k (ex_intro _ b G) X a ltac:(unfold q in L;lia)) as R.
  apply far in R. destruct R as [P Q].
  apply (strip _ _ _ (a*s-c)%nat P);[unfold q in *;lia|].
  rewrite <-H. apply Z.divide_mul_r,A;lia.
Qed.

Lemma stream_quotient k q m f g u : regular k q ->
   (forall t,u*f t=poly k t*g t) ->
   stream k (S m) f -> stream k m g.
Proof.
  intros R H [c A]. exists (c+q)%nat;intros a L.
  destruct (A a ltac:(lia)) as [n N]. destruct (R a ltac:(lia)) as [i I].
  exists (Nat.max i n). intros j J F.
  destruct (le_dec (a*m) (c+q)) as [B|B].
  { replace (a*m-(c+q))%nat with O by lia;apply Z.divide_1_l. }
  destruct (far _ _ (I j ltac:(lia) F)) as [P Q].
  apply (strip _ _ _ (a*S m-c)%nat P);[nia|].
  rewrite <-H. apply Z.divide_mul_r,N;auto;lia.
Qed.

Theorem total_degree k q x s m f d :
  (0<k)%nat -> endless k -> regular k q -> poly k x<>0 ->
  within d f -> (exists z,f z<>0) -> fixed x s f -> stream k m f ->
  (k*m+s<=d)%nat.
Proof.
  intros K E R X. revert f d. induction m;intros f d D [z Z0] Fx H.
  - destruct (classify _ _ D) as [C|[j [J U]]];[contradiction (Z0 (C z))|].
    pose proof (fixed_degree _ _ _ _ U Fx);nia.
  - pose proof (deeper k (S m) f d ltac:(lia) E D H) as P.
    assert (L:(k<=d)%nat).
    { destruct (le_dec k d);[assumption|]. destruct (classify _ _ D) as [C|[j [J U]]].
      - contradiction (Z0 (C z)).
      - exfalso. exact (no_smaller k j ltac:(lia) f U P). }
    destruct (whole_factor _ _ _ K D P) as [u [g [U [G V]]]].
    assert (A:g z<>0) by (specialize (V z);intro T;rewrite T in V;nia).
    pose proof (IHm _ _ G (ex_intro _ z A)
       (fixed_quotient _ _ _ _ _ _ X V Fx)
       (stream_quotient _ _ _ _ _ _ R V H)).
    nia.
Qed.

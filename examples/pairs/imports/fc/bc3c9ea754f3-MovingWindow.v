(* Allow either end of the interval to cut through a period.
   Its first row is chosen after the price and threshold. *)
From Stdlib Require Import Arith Bool List ZArith Lia.
Require Import StripeCell CleanList ManyRows MeterTable StripeProof FourSites.
Import ListNotations.
Open Scope nat_scope.

Definition population b d a X :=
  length (filter (fun n=>Nat.eqb (n mod 2^d) b) (seq a X)).
Definition inside b d a X xs :=
  NoDup xs /\ forall k,In k xs -> a<=k /\ k<a+X /\ k mod 2^d=b /\ shortage k.

Definition uniform b d r s :=
  exists M,0<M /\ exists B,forall a X,B<=X ->
  0<population b d a X /\ exists xs,inside b d a X xs /\
    (M*r+1)*population b d a X<=M*s*length xs.

Lemma retain c e j n : width c<=e -> fits c n -> fits c (j*2^e+n).
Proof.
  intros L F. rewrite reading_of in *.
  replace (j*2^e+n) with (n+(j*2^(e-width c))*2^width c) by
    (rewrite <-Nat.mul_assoc,<-Nat.pow_add_r,Nat.sub_add by exact L;lia).
  rewrite Nat.Div0.mod_add;exact F.
Qed.

Lemma translate b d e t a X j us :
   forallb check us=true -> forallb (contained b d e) us=true -> disjoint us=true ->
   a<=j*2^e -> j*2^e+t*2^e<=a+X ->
   inside b d a X (map (Nat.add (j*2^e)) (gather e t us)).
Proof.
  intros C H D A L. split.
  - apply NoDup_map_NoDup_ForallPairs;[intros x y U V E;lia|].
    now apply distinct.
  - intros k K. apply in_map_iff in K;destruct K as [n [<- J]].
    apply in_flat_map in J;destruct J as [u [U V]].
    rewrite forallb_forall in C,H. specialize (C _ U). specialize (H _ U).
    destruct (contained_ok _ _ _ _ H) as [[_ P] R].
    pose proof (before _ _ _ _ C P V).
    pose proof (retain _ _ j _ P (copy_fits _ _ _ _ C V)) as T.
    split;[lia|]. split;[lia|]. split;[now apply R|exact (reading _ _ T C)].
Qed.

Lemma upper_any b d e t a X j :
   b<2^d -> d<=e -> j*2^e<=a -> a+X<=(j+t)*2^e ->
   population b d a X<=t*2^(e-d).
Proof.
  intros B L A W.
  set (xs:=filter (fun n=>Nat.eqb (n mod 2^d) b) (seq a X)).
  assert (H:forall n,In n xs -> a<=n /\ n<a+X /\ n mod 2^d=b).
  { intros n N. apply filter_In in N;rewrite in_seq,Nat.eqb_eq in N;lia. }
  set (f:=fun n=>n-j*2^e).
  assert (U:NoDup (map f xs)).
  { apply NoDup_map_NoDup_ForallPairs;[|apply NoDup_filter,seq_NoDup].
    intros x y V Z0 G. pose proof (H x V);pose proof (H y Z0). unfold f in G;lia. }
  assert (I:incl (map f xs) (filter (fun n=>Nat.eqb (n mod 2^d) b) (seq 0 (t*2^e)))).
  { intros y Y. apply in_map_iff in Y. destruct Y as [x [<- J]].
    destruct (H _ J) as [Q [R S0]]. apply filter_In;split.
    - rewrite in_seq. unfold f;nia.
    - apply Nat.eqb_eq. replace x with (f x+j*2^e) in S0 by (unfold f;lia).
      replace (f x+j*2^e) with (f x+(j*2^(e-d))*2^d) in S0 by
        (rewrite <-Nat.mul_assoc,<-Nat.pow_add_r,Nat.sub_add by exact L;lia).
      now rewrite Nat.Div0.mod_add in S0. }
  pose proof (NoDup_incl_length U I) as V. rewrite length_map in V.
  apply Nat.le_trans with (members b d (t*2^e));[exact V|].
  destruct t.
  - reflexivity.
  - apply (proj2 (upper b d (S t*2^e) (S t*2^(e-d)) B
      ltac:(assert (2^d<=2^e) by (apply Nat.pow_le_mono_r;lia);nia)
      ltac:(rewrite <-Nat.mul_assoc,<-Nat.pow_add_r,Nat.sub_add by exact L;lia))).
Qed.

Lemma cushion m r s D A L H :
  r*D<s*A -> 3*(2*r*D+1)<=m -> m*A<=L -> H<=(m+3)*D ->
  (2*D*r+1)*H<=2*D*s*L.
Proof.
  intros K T W P.
  assert (Y:(2*D*r+1)*(m+3)<=2*s*L).
  { pose proof (Nat.mul_le_mono_l _ _ m K).
    pose proof (Nat.mul_le_mono_l _ _ s W). nia. }
  apply Nat.le_trans with ((2*D*r+1)*((m+3)*D));[now apply Nat.mul_le_mono_l|].
  rewrite Nat.mul_assoc.
  replace (2*D*s*L) with (2*s*L*D) by ring. now apply Nat.mul_le_mono_r.
Qed.

Lemma from_book b d e r s us : forallb check us=true ->
   certificate b d e r s us=true -> uniform b d r s.
Proof.
  intros C A. destruct (margin _ _ _ _ _ _ A) as [D [R [Q [N H]]]].
  set (u:=2^(e-d)) in *.
  assert (P:0<u) by (unfold u;pose proof (Nat.pow_nonzero 2 (e-d) ltac:(lia));lia).
  assert (W:2^e=u*2^d) by
     (unfold u;rewrite <-Nat.pow_add_r,Nat.sub_add by exact D;reflexivity).
  assert (T:0<2^e) by (pose proof (Nat.pow_nonzero 2 e ltac:(lia));lia).
  exists (2*u);split;[lia|].
  exists (2^e*(3*(2*r*u+1)+1)).
  intros a X L. set (m:=X/2^e-1). set (j:=a/2^e).
  assert (M:3*(2*r*u+1)<=m).
  { unfold m. pose proof (Nat.div_le_lower_bound X (2^e) _ ltac:(lia) L);lia. }
  assert (U:j*2^e<=a<(j+1)*2^e).
  { pose proof (Nat.div_mod a (2^e) ltac:(lia)).
    pose proof (Nat.mod_upper_bound a (2^e) ltac:(lia)).
    unfold j;nia. }
  assert (V:(m+1)*2^e<=X<(m+2)*2^e).
  { pose proof (Nat.div_mod X (2^e) ltac:(lia)).
    pose proof (Nat.mod_upper_bound X (2^e) ltac:(lia)).
    assert (E:m+1=X/2^e) by (unfold m in *;lia).
    rewrite E. nia. }
  pose proof (upper_any b d e (m+3) a X j R D (proj1 U) ltac:(nia)) as J.
  set (ys:=map (Nat.add ((j+1)*2^e)) (gather e m us)).
  assert (K:inside b d a X ys) by
    (apply (translate b d e m a X (j+1) us C Q N);nia).
  assert (Y:length ys=m*value e us) by (unfold ys;rewrite length_map,row_size;reflexivity).
  split.
  - assert (G:0<length ys) by (rewrite Y;assert (0<value e us) by nia;nia).
    destruct ys as [|n ns];[cbn in G;lia|].
    destruct (proj2 K n (or_introl eq_refl)) as [X1 [X2 [X3 _]]].
    unfold population. assert (I:In n (filter (fun z=>z mod 2^d=?b) (seq a X))).
    { apply filter_In;rewrite in_seq,Nat.eqb_eq;auto. }
    destruct (filter _ _);[contradiction|cbn;lia].
  - exists ys;split;[assumption|].
    apply (cushion m r s u (value e us));auto;lia.
Qed.

Theorem every_interval :
    uniform 78 7 11 12 /\ uniform 59 7 3 4 /\
    uniform 14 5 47 48 /\ uniform 27 5 15 16.
Proof.
  split;[exact (from_book _ _ _ _ _ _ stripeEven_ok test78)|].
  split;[exact (from_book _ _ _ _ _ _ stripeOdd_ok test59)|].
  split;[exact (from_book _ _ _ _ _ _ evenChecks test14)|
         exact (from_book _ _ _ _ _ _ oddChecks test27)].
Qed.

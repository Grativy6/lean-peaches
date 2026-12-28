(* Count whole periods from below and one extra period from above.
   The endpoints are ordinary strict integer cutoffs. *)
From Stdlib Require Import List Arith ZArith Bool Lia.
Require Import PolynomialRows FourSites StripeCell CleanList.
Import ListNotations.
Open Scope nat_scope.

Definition origin c := Z.to_nat (word c).
Definition step c := 2^width c.
Definition row c i := origin c+i*step c.
Definition copies e t c :=
  map (row c) (seq 0 (t*2^(e-width c))).
Definition gather e t (us:list Fact) :=
   flat_map (fun u=>copies e t (label u)) us.
Lemma row_size e t us : length (gather e t us)=t*value e us.
Proof.
  unfold gather. induction us;[cbn;lia|].
  cbn [flat_map value]. rewrite length_app,IHus. unfold copies.
  rewrite length_map,length_seq;ring.
Qed.
Lemma step_pos c : 0<step c.
Proof. unfold step;pose proof (Nat.pow_nonzero 2 (width c) ltac:(lia));lia. Qed.
Lemma row_bounds u : check u=true ->
  origin (label u)<step (label u) /\ Z.of_nat (origin (label u))=word (label u).
Proof.
  intro C. destruct (small _ C) as [L H].
  assert (P:Z.of_nat (step (label u))=bits (width (label u))) by
     (unfold step;rewrite Nat2Z.inj_pow;reflexivity).
  unfold origin;lia.
Qed.
Lemma copy_fits e t u k : check u=true -> In k (copies e t (label u)) ->
  fits (label u) k.
Proof.
  intros A H. apply in_map_iff in H. destruct H as [i [<- I]].
  destruct (row_bounds _ A) as [L P].
  rewrite reading_of. unfold row,step in *.
  rewrite Nat.Div0.mod_add,Nat.mod_small by assumption;assumption.
Qed.
Lemma before e t u k : check u=true -> width (label u)<=e ->
    In k (copies e t (label u)) -> k<t*2^e.
Proof.
  intros C H R. apply in_map_iff in R;destruct R as [i [<- I]].
  rewrite in_seq in I. destruct (row_bounds _ C) as [B J].
  set (w:=width (label u)) in *.
  assert (M:(S i)*2^w<=t*2^(e-w)*2^w) by (apply Nat.mul_le_mono_r;lia).
  rewrite <-Nat.mul_assoc,<-Nat.pow_add_r,Nat.sub_add in M by assumption.
  unfold row. unfold step in B|-*. fold w in B|-*. nia.
Qed.

Lemma single e t c : NoDup (copies e t c).
Proof.
  apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
  intros x y X Y G. unfold row in G. pose proof (step_pos c);nia.
Qed.
Theorem distinct e t us :
    forallb check us=true -> disjoint us=true -> NoDup (gather e t us).
Proof.
  unfold gather. induction us as [|u us I];[constructor|].
  cbn [forallb disjoint]. rewrite !Bool.andb_true_iff.
  intros [A B] [D F]. cbn [flat_map].
  apply NoDup_app;[apply single|auto|].
  intros k L R. apply in_flat_map in R;destruct R as [v [V X]].
  rewrite forallb_forall in B,D.
  exact (collision u v k (D v V) (copy_fits _ _ _ _ A L) (copy_fits _ _ _ _ (B v V) X)).
Qed.

Definition members b d X :=
   length (filter (fun n=>Nat.eqb (n mod 2^d) b) (seq 0 X)).
Definition evidence b d X xs :=
   NoDup xs /\ forall k,In k xs -> k<X /\ k mod 2^d=b /\ shortage k.
Lemma covered b d e X t us :
    forallb check us=true -> forallb (contained b d e) us=true -> disjoint us=true ->
    t*2^e<=X -> evidence b d X (gather e t us).
Proof.
  intros A B D L. split;[exact (distinct _ _ _ A D)|].
  intros k H. apply in_flat_map in H;destruct H as [u [U V]].
  rewrite forallb_forall in A,B. specialize (A _ U). specialize (B _ U).
  destruct (contained_ok _ _ _ _ B) as [[Q P] R].
  pose proof (copy_fits _ _ _ _ A V) as F.
  split;[apply Nat.lt_le_trans with (t*2^e);[exact (before _ _ _ _ A P V)|exact L]|].
  split;[exact (R k F)|exact (reading k u F A)].
Qed.

Lemma upper b d X n :
  b<2^d -> b<X -> X<=n*2^d -> 0<members b d X<=n.
Proof.
  intros P B H. unfold members.
  set (xs:=filter (fun z=>Nat.eqb (z mod 2^d) b) (seq 0 X)).
  assert (Y:In b xs).
  { unfold xs;apply filter_In;split;[apply in_seq;lia|]. rewrite Nat.mod_small by exact P.
    apply Nat.eqb_refl. }
  split.
  - destruct xs;[contradiction|cbn;lia].
  - set (f:=fun i=>i/2^d).
    assert (I:forall k,In k xs -> k<X /\ k mod 2^d=b).
    { intros k K. apply filter_In in K;rewrite in_seq,Nat.eqb_eq in K;lia. }
    assert (D:NoDup (map f xs)).
    { apply NoDup_map_NoDup_ForallPairs;[|apply NoDup_filter,seq_NoDup].
      intros x y U V E. unfold f in E.
      pose proof (Nat.div_mod x (2^d) ltac:(lia)) as A.
      pose proof (Nat.div_mod y (2^d) ltac:(lia)) as C.
      rewrite E in A. specialize (I x U) as J. specialize (I y V) as K. lia. }
    assert (L:incl (map f xs) (seq 0 n)).
    { intros z Z0. apply in_map_iff in Z0;destruct Z0 as [k [<- K]].
      apply in_seq. split;[lia|]. unfold f. apply Nat.Div0.div_lt_upper_bound.
      specialize (I k K). nia. }
    pose proof (NoDup_incl_length D L) as F.
    rewrite length_seq,length_map in F;exact F.
Qed.

Lemma enough m r s D A L H :
  r*D<s*A -> 2*r*D+1<=m -> m*A<=L -> H<=(m+1)*D ->
  (2*D*r+1)*H<=2*D*s*L.
Proof.
  intros K T W P.
  assert (Y:(2*D*r+1)*(m+1)<=2*s*L).
  { pose proof (Nat.mul_le_mono_l _ _ m K).
    pose proof (Nat.mul_le_mono_l _ _ s W). nia. }
  apply Nat.le_trans with ((2*D*r+1)*((m+1)*D));[now apply Nat.mul_le_mono_l|].
  rewrite Nat.mul_assoc.
  replace (2*D*s*L) with (2*s*L*D) by ring. now apply Nat.mul_le_mono_r.
Qed.

Definition above b d r s :=
   exists M, 0<M /\ exists B, forall X,B<=X ->
    0<members b d X /\ exists xs,evidence b d X xs /\
        (M*r+1)*members b d X <= M*s*length xs.

Theorem ordinary b d e r s us : forallb check us=true ->
    certificate b d e r s us=true -> above b d r s.
Proof.
  intros C A. destruct (margin _ _ _ _ _ _ A) as [L [B [H [D U]]]].
  set (W:=2^(e-d)) in *.
  assert (Y:0<W) by (unfold W;pose proof (Nat.pow_nonzero 2 (e-d) ltac:(lia));lia).
  assert (Z0:0<2^d) by (pose proof (Nat.pow_nonzero 2 d ltac:(lia));lia).
  assert (Z1:2^e=W*2^d).
  { unfold W;rewrite <-Nat.pow_add_r,Nat.sub_add by assumption;reflexivity. }
  exists (2*W);split;[lia|].
  exists (2^e*(2*r*W+1));intros X G.
  set (m:=X/2^e).
  assert (J:2*r*W+1<=m) by (apply Nat.div_le_lower_bound;[nia|assumption]).
  assert (Q:m*2^e<=X).
  { pose proof (Nat.Div0.mul_div_le X (2^e));unfold m;nia. }
  assert (X1:b<X) by nia.
  assert (X2:X<=(m+1)*W*2^d).
  { rewrite <-Nat.mul_assoc,<-Z1.
    pose proof (Nat.div_mod X (2^e) ltac:(nia)) as A0.
    pose proof (Nat.mod_upper_bound X (2^e) ltac:(nia)). fold m in A0. nia. }
  destruct (upper b d X _ B X1 X2) as [nonempty bound]. split;[assumption|].
  exists (gather e m us). split;[exact (covered _ _ _ _ _ _ C H D Q)|].
  rewrite row_size. exact (enough _ _ _ _ _ _ _ U J (le_n _) bound).
Qed.

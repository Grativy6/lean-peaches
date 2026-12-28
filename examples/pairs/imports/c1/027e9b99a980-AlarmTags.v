(* A wait is a lower bound on the date of a future ring. The tag is
   sent once. The chosen wait can come later. *)
From Stdlib Require Import Arith Lia List.
Require Import LastSignal.
Open Scope nat_scope.

Definition after k n w := exists j,n+w<=j /\ bell j k.
Definition usingTag k D H states (tag:nat->nat) :=
    (forall n,tag n<states) /\
    forall n m,n mod D=m mod D -> tag n=tag m ->
      forall w,w<=H -> (after k n w <-> after k m w).
Definition recovers k D H states := exists tag,usingTag k D H states tag.
Definition ceiling D H := (H+D-1)/D.
Definition blocks N D H := Nat.min (N/D) (ceiling D H).
Definition price N D H := 2+blocks N D H.
Definition ticket N D H n :=
   if n<=?N then S (Nat.min ((N-n)/D) (ceiling D H)) else 0.
Definition answer N D r a w := 0<a /\ w<=D*(a-1)+(N+D-r) mod D.

Lemma deadline k N n w : last k N -> (after k n w <-> n+w<=N).
Proof.
  intros [Y Z]. split.
  - intros [j [L J]]. specialize (Z j J). lia.
  - intro L;exists N;auto.
Qed.
Lemma ceil_upper D H : 0<D -> H<=D*ceiling D H.
Proof.
  intro P. unfold ceiling.
  pose proof (Nat.div_mod (H+D-1) D ltac:(lia)).
  pose proof (Nat.mod_upper_bound (H+D-1) D ltac:(lia)). lia.
Qed.
Lemma ceil_lower i D H : 0<D -> i<ceiling D H -> i*D<H.
Proof.
  intros P L. unfold ceiling in L.
  pose proof (Nat.Div0.mul_div_le (H+D-1) D).
  pose proof (Nat.mul_le_mono_l _ _ D L). nia.
Qed.
Lemma room N D H n : ticket N D H n<price N D H.
Proof.
  unfold price,blocks,ticket.
  pose proof (Nat.Div0.div_le_mono (N-n) N D ltac:(lia)).
  destruct (n<=?N);lia.
Qed.
Lemma decode k N D H n w : last k N -> 0<D -> w<=H ->
   (answer N D (n mod D) (ticket N D H n) w <-> after k n w).
Proof.
  intros L P W. rewrite (deadline _ _ _ _ L). unfold ticket,answer.
  destruct (Nat.leb_spec n N) as [A|A];[|lia].
  assert (Q:(N+D-n mod D) mod D=(N-n) mod D).
  { pose proof (Nat.div_mod n D ltac:(lia)).
    replace (N+D-n mod D) with (N-n+(n/D+1)*D) by nia.
    apply Nat.Div0.mod_add. }
  rewrite Q. replace (S (Nat.min ((N-n)/D) (ceiling D H))-1)
     with (Nat.min ((N-n)/D) (ceiling D H)) by lia.
  destruct (le_dec ((N-n)/D) (ceiling D H)) as [B|B].
  - rewrite Nat.min_l by lia. pose proof (Nat.div_mod (N-n) D ltac:(lia));lia.
  - rewrite Nat.min_r by lia.
    pose proof (ceil_upper D H P).
    pose proof (Nat.Div0.mul_div_le (N-n) D).
    pose proof (Nat.mul_le_mono_l _ _ D (Nat.lt_le_incl _ _ (proj1 (Nat.nle_gt _ _) B))). lia.
Qed.
Lemma ticket_ok k N D H states : last k N -> 0<D -> price N D H<=states ->
  usingTag k D H states (ticket N D H).
Proof.
  intros L P S0. split;[intro n;pose proof (room N D H n);lia|].
  intros n m X Y w W. rewrite <- (decode k N D H n w L P W),<- (decode k N D H m w L P W).
  now rewrite X,Y.
Qed.

Definition sample N D i :=
   match i with O=>N+D | S j=>N-j*D end.
Lemma within_block N D H i : S i<price N D H ->
    i*D<=N /\ i<=ceiling D H.
Proof.
  unfold price,blocks. intro L.
  assert (B:i<=N/D) by lia. pose proof (Nat.Div0.mul_div_le N D).
  split;[nia|lia].
Qed.
Lemma phase N D H i : i<price N D H -> sample N D i mod D=N mod D.
Proof.
  intros I. destruct i;cbn [sample].
  - replace (N+D) with (N+1*D) by lia. apply Nat.Div0.mod_add.
  - destruct (within_block _ _ _ _ I) as [L _].
    pose proof (Nat.Div0.mod_add (N-i*D) i D) as E.
    rewrite Nat.sub_add in E by assumption. symmetry;exact E.
Qed.
Lemma separate k N D H states tag i j :
   last k N -> 0<D -> usingTag k D H states tag ->
   i<j -> j<price N D H -> tag (sample N D i)<>tag (sample N D j).
Proof.
  intros L P [B T] I J E.
  assert (G:sample N D i mod D=sample N D j mod D).
  { rewrite (phase N D H _ ltac:(exact (Nat.lt_trans _ _ _ I J))), (phase _ _ _ _ J). reflexivity. }
  specialize (T _ _ G E). destruct j;[lia|].
  destruct (within_block _ _ _ _ J) as [R C].
  destruct i.
  - specialize (T 0 ltac:(lia)). rewrite !(deadline k N _ _ L) in T. cbn [sample] in T. lia.
  - assert (U:i<ceiling D H) by lia.
    pose proof (ceil_lower _ _ _ P U).
    specialize (T (S (i*D)) ltac:(lia)).
    rewrite !(deadline k N _ _ L) in T. cbn [sample] in T. nia.
Qed.
Theorem exact_price k N D H states :
  last k N -> 0<D ->
  (recovers k D H states <-> price N D H<=states).
Proof.
  intros L P. split.
  - intros [tag T].
    set (f:=fun i=>tag (sample N D i)).
    set (xs:=seq 0 (price N D H)).
    assert (U:NoDup (map f xs)).
    { apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
      intros x y X Y E. unfold xs in X,Y. rewrite in_seq in X,Y.
      destruct (Nat.lt_trichotomy x y) as [I|[I|I]];[|exact I|];exfalso.
      - exact (separate k N D H states tag x y L P T I ltac:(lia) E).
      - exact (separate k N D H states tag y x L P T I ltac:(lia) (eq_sym E)). }
    assert (I:incl (map f xs) (seq 0 states)).
    { intros i A. apply in_map_iff in A;destruct A as [x [<- X]].
      apply in_seq. split;[lia|]. apply (proj1 T). }
    pose proof (NoDup_incl_length U I). unfold xs in *. rewrite length_map,!length_seq in H0;exact H0.
  - intro S0;exists (ticket N D H). exact (ticket_ok _ _ _ _ _ L P S0).
Qed.

Lemma always k D H states : k<=1 -> (recovers k D H states <-> 1<=states).
Proof.
  intro K;split.
  - intros [f [C _]]. specialize(C 0);lia.
  - intro A. exists (fun _=>0). split;[intros;lia|].
    assert (W:forall n w,after k n w).
    { intros n w. destruct ((proj2 (exact_end k) K) (n+w)) as [x [L V]].
      exists x;split;[exact L|exact (proj2 (SevenLamps.power_law _ _) V)]. }
    intros;split;intros;apply W.
Qed.

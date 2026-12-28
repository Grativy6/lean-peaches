(* Arbitrary finite position lists, including probes far above the
   count period. Realize a word padded by zeros through the last probe. *)
From Stdlib Require Import List ZArith Arith PeanoNat Lia Bool.
Require Import PolynomialRows SplitRows FitWord Cells20 RowCharge Panels20.
Import ListNotations.
Open Scope Z_scope.
Local Opaque P pass word.
Fixpoint reach (l:Panel) :=
  match l with []=>O | i::r=>Nat.max (S i) (reach r) end.
Lemma width l i : In i l -> (i<reach l)%nat.
Proof.
  induction l;cbn [In reach];[easy|]. intros [-> |X];[lia|specialize (IHl X);lia].
Qed.
Definition extent d := (3+d)%nat.

Lemma pad d x N l : (6<=d)%nat -> pass d x ->
  exists z,N<=z /\ pass d z /\ close 8 z x /\
    equal l (word z) (obs (extent d) x).
Proof.
  intros D X. set (w:=extent d). set (L:=Nat.max w (reach l)).
  assert (U:(w<=L)%nat) by (unfold L;lia).
  assert (K:0<=obs w x<bits L).
  { pose proof (Z.mod_pos_bound (word x) _ (positive w)).
    pose proof (Z.pow_le_mono_r 2 (Z.of_nat w) (Z.of_nat L) ltac:(lia) ltac:(lia)).
    unfold obs,bits in *;lia. }
  destruct (any L x (obs w x) N K) as [z [Z [A B]]].
  assert (H:obs w z=obs w x).
  { rewrite <-(crop _ _ _ U),B. apply crop;lia. }
  pose proof (proj1 (same_side w _ _ A) H) as E.
  exists z. split;[easy|]. split.
  - exact (proj2 (clock d z x ltac:(lia) E) X).
  - split;[apply (reduce _ (S w));[unfold w,extent;lia|easy]|].
    intros i I. change (digit (word z) i=digit (obs w x) i).
    rewrite <-B. unfold digit,obs,bits. apply eq_sym,Z.mod_pow2_bits_low.
    pose proof (width l i I). unfold L;lia.
Qed.

Definition Edge := (Z*Z)%type.
Definition test d (e:Edge) :=
   (check d (fst e) && check d (snd e) &&
    negb (Z.eqb (fst e mod bits 8) (snd e mod bits 8)))%bool.
Definition mask w (e:Edge) := Z.lxor (obs w (fst e)) (obs w (snd e)).
Definition covers (l:Panel) (w:nat) (ms:list Z) :=
  forall x, In x ms -> exists i, In i l /\ (i<w)%nat /\ digit x i=true.
Lemma force d D N l x y :
   good d N l -> (6<=D)%nat -> (d<=D)%nat ->
   test D (x,y)=true ->
   exists i,In i l /\ (i<extent D)%nat /\ digit (mask (extent D) (x,y)) i=true.
Proof.
  intros G H L T. unfold test in T. cbn [fst snd] in T.
  rewrite !andb_true_iff,!check_ok,negb_true_iff,Z.eqb_neq,<-mod_eq in T.
  destruct T as [[X Y] E].
  destruct (pad _ _ N l H X) as [a [A [V [C I]]]].
  destruct (pad _ _ N l H Y) as [b [B [U [F J]]]].
  set (w:=extent D). set (z:=mask w (x,y)).
  destruct (existsb (digit z) l) eqn:R.
  - apply existsb_exists in R as [i [M Q]]. exists i. split;[easy|]. split;[|exact Q].
    destruct (lt_dec i w);[easy|].
    unfold z,mask,digit,obs,bits in Q;cbn [fst snd] in Q.
    rewrite Z.lxor_spec,!Z.mod_pow2_bits_high in Q by lia;discriminate.
  - exfalso. apply E.
    assert (K:equal l (word a) (word b)).
    { intros i M. rewrite (I _ M),(J _ M).
      assert (Z0:digit z i=false).
      { destruct (digit z i) eqn:T;[|easy].
        assert (Z1:existsb (digit z) l=true) by (rewrite existsb_exists;exists i;easy).
        congruence. }
      unfold z,mask,digit in Z0. cbn [fst snd] in Z0. rewrite Z.lxor_spec in Z0.
      unfold w in Z0. unfold digit. destruct Z.testbit, Z.testbit;easy. }
    pose proof (G a b A B (relax _ _ _ L V) (relax _ _ _ L U) K) as W.
    exact (chain _ _ _ _ (turn _ _ _ C)
       (chain _ _ _ _ (reduce 8 (target d) _ _ (Nat.le_max_l _ _) W) F)).
Qed.

Lemma edges d D N l es : good d N l -> (6<=D)%nat -> (d<=D)%nat ->
   forallb (test D) es=true -> covers l (extent D) (map (mask (extent D)) es).
Proof.
  intros G H L T. rewrite forallb_forall in T.
  intros x X. apply in_map_iff in X as [[a b] [<- A]].
  exact (force _ _ _ _ _ _ G H L (T _ A)).
Qed.

Fixpoint search w n (es:list Z) {struct n} :=
  match es with
  | []=>true
  | x::xs=>match n with
    | O=>false
    | S b=>existsb (fun i=>if digit x i
      then search w b (filter (fun a=>negb (digit a i)) xs) else false) (seq 0 w)
    end
  end.
Lemma necessary w n l es :
  (length l<=n)%nat -> covers l w es -> search w n es=true.
Proof.
  revert l es. induction n as [|n ih];intros l [|x xs] L C;try easy.
  - destruct (C x (or_introl eq_refl)) as [i [I _]].
    destruct l;cbn in *;easy || lia.
  - destruct (C x (or_introl eq_refl)) as [i [I [W M]]].
    cbn [search]. rewrite existsb_exists. exists i. split;[apply in_seq;lia|].
    rewrite M. apply (ih (remove Nat.eq_dec i l)).
    + pose proof (remove_length_lt Nat.eq_dec l i I);lia.
    + intros y Y. rewrite filter_In,negb_true_iff in Y.
      destruct (C y (or_intror (proj1 Y))) as [j [J [U V]]].
      exists j. split;[apply in_in_remove;[intro E;subst j;destruct Y;congruence|easy]|easy].
Qed.

Definition challenge D n es :=
  (forallb (test D) es && negb (search (extent D) n (map (mask (extent D)) es)))%bool.
Lemma fails D n es : (6<=D)%nat -> challenge D n es=true ->
   forall d N b,(d<=D)%nat -> sufficient d N b -> (n<b)%nat.
Proof.
  intros G H d N b K [l [L A]]. unfold challenge in H.
  rewrite Bool.andb_true_iff,negb_true_iff in H. destruct H as [P T].
  destruct (le_dec b n) as [R|R];[|lia].
  rewrite (necessary _ _ _ _ (Nat.le_trans _ _ _ L R) (edges _ _ _ _ _ A G K P)) in T.
  discriminate.
Qed.

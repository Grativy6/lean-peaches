(* Start positions are offsets 0,...,n-1. The first report must work
   before the sender learns which plan the receiver has. *)
From Stdlib Require Import List Arith PeanoNat Bool Lia.
Require RunNames.
Import ListNotations.

Definition Plan := nat->bool.
Definition Word := nat->nat.
Definition legal n q (s:Plan) :=
   (forall i,s i=true -> i<n) /\
   forall i j,s i=true -> s j=true -> i<j -> i+q<=j.
Definition names (s:Plan) (f:Word) :=
   exists read:nat->nat,forall i,s i=true -> read (f i)=i.
Definition early n q f := forall s,legal n q s -> names s f.
Definition complete n (f g:Word) :=
   exists read:nat->nat->nat,forall i,i<n -> read (f i) (g i)=i.
Definition small n p (f:Word) := forall i,i<n -> f i<p.
Definition works n q p r f g := small n p f /\ small n r g /\ early n q f /\ complete n f g.
Definition possible n q p r := exists f g,works n q p r f g.
Definition narrow n q (f:Word) :=
   forall i j,i<n -> j<n -> i<j -> f i=f j -> j<i+q.

Lemma read_out s f : names s f ->
  forall i j,s i=true -> s j=true -> f i=f j -> i=j.
Proof. intros [r R] i j I J E. rewrite <-(R _ I),<-(R _ J),E;easy. Qed.
Lemma lookup n (s:Plan) f :
  (forall i,s i=true -> i<n) ->
  (forall i j,s i=true -> s j=true -> f i=f j -> i=j) -> names s f.
Proof.
  intros W N.
  exists (fun a=>match find (fun i=>s i && (f i=?a)) (seq 0 n) with
    | Some x=>x | None=>0 end). intros i I.
  destruct (find _ _) as [x|] eqn:E.
  - apply find_some in E as [_ A]. rewrite andb_true_iff,Nat.eqb_eq in A. apply N;easy.
  - pose proof (find_none _ _ E i ltac:(apply in_seq;specialize (W i I);lia)) as A.
    cbn beta in A. rewrite I,Nat.eqb_refl in A;easy.
Qed.
Lemma early_iff n q f : early n q f <-> narrow n q f.
Proof.
  split.
  - intros R i j I J L E. destruct (lt_dec j (i+q));[easy|].
    set (s:=fun k=>(k=?i)||(k=?j)).
    assert (A : forall k,s k=true <-> k=i \/ k=j).
    { intro k. unfold s. rewrite orb_true_iff,!Nat.eqb_eq;easy. }
    assert (P : legal n q s).
    { split.
      - intros k K. apply A in K;lia.
      - intros x y X Y U. apply A in X,Y;lia. }
    pose proof (read_out _ _ (R s P) i j (proj2 (A _) (or_introl eq_refl))
      (proj2 (A _) (or_intror eq_refl)) E);lia.
  - intros H s [L G]. apply (lookup n);[easy|].
    intros i j I J E. specialize (L i I) as X. specialize (L j J) as Y.
    destruct (Nat.lt_trichotomy i j) as [U|[U|U]];[|easy|].
    + specialize (H _ _ X Y U E). specialize (G _ _ I J U);lia.
    + specialize (H _ _ Y X U (eq_sym E)). specialize (G _ _ J I U);lia.
Qed.
Lemma complete_iff n f g : complete n f g <->
  forall i j,i<n -> j<n -> f i=f j -> g i=g j -> i=j.
Proof.
  split.
  - intros [r R] i j I J E H. rewrite <-(R _ I),<-(R _ J),E,H;easy.
  - intro H. exists (fun a b=>match find (fun i=>(f i=?a) && (g i=?b)) (seq 0 n) with
     | Some x=>x | None=>0 end).
    intros i I. destruct (find _ _) as [x|] eqn:E.
    + apply find_some in E as [M V]. apply in_seq in M. rewrite andb_true_iff,!Nat.eqb_eq in V.
      apply H;easy || lia.
    + pose proof (find_none _ _ E i ltac:(apply in_seq;lia)) as K.
      cbn beta in K. rewrite !Nat.eqb_refl in K;easy.
Qed.

Lemma fit n p f : small n p f ->
  (forall i j,i<n -> j<n -> f i=f j -> i=j) -> n<=p.
Proof.
  intros B E. apply (proj1 (RunNames.capacity_law _ _)).
  exists f. split;[exact B|apply (proj2 (RunNames.label_law _ _));exact E].
Qed.

Definition pack (r:nat) (f g:Word) x := f x*r+g x.
Lemma room n p r f g : small n p f -> small n r g -> complete n f g -> n<=p*r.
Proof.
  intros P R H. apply (fit _ _ (pack r f g)).
  - intros i I. unfold pack. specialize (P i I);specialize (R i I);nia.
  - intros i j I J. unfold pack. intro E.
    pose proof (R i I). pose proof (R j J).
    assert (Y : f i=f j) by (destruct (Nat.lt_trichotomy (f i) (f j)) as [K|[K|K]];nia).
    apply (proj1 (complete_iff _ _ _) H i j I J);[easy|rewrite Y in E;lia].
Qed.
Lemma coarse n q p f : 0<q -> small n p f -> early n q f -> n<=p*q.
Proof.
  intros Q P A. apply early_iff in A.
  apply (room n p q f (fun i=>i mod q));[easy|intros i _;apply Nat.mod_upper_bound;lia|].
  apply complete_iff. intros i j I J E M.
  pose proof (Nat.div_mod i q ltac:(lia)). pose proof (Nat.div_mod j q ltac:(lia)).
  destruct (Nat.lt_trichotomy i j) as [U|[U|U]];[|easy|].
  - specialize (A i j I J U E). assert (i/q<j/q) by nia. nia.
  - specialize (A j i J I U (eq_sym E)). assert (j/q<i/q) by nia. nia.
Qed.
Definition head w (i:nat) := i/w.
Definition tail w (i:nat) := i mod w.

Lemma divide n q p r w : 0<w -> w<=q -> w<=r -> n<=p*w ->
   works n q p r (head w) (tail w).
Proof.
  intros W Q R P. unfold head,tail. split.
  - intros i I. apply Nat.Div0.div_lt_upper_bound;nia.
  - split.
    + intros i I. pose proof (Nat.mod_upper_bound i w ltac:(lia));lia.
    + split.
      * apply early_iff. intros i j I J L E.
        pose proof (Nat.div_mod i w ltac:(lia)). pose proof (Nat.div_mod j w ltac:(lia)).
        pose proof (Nat.mod_upper_bound j w ltac:(lia)). nia.
      * exists (fun a b=>w*a+b). intros i _. symmetry. apply Nat.div_mod;lia.
Qed.

Theorem together n q p r : 0<q ->
   (possible n q p r <-> n<=p*q /\ n<=p*r).
Proof.
  intro Q. split.
  - intros [f [g [F [G [A B]]]]]. split;[exact (coarse n q p f Q F A)|exact (room n p r f g F G B)].
  - intros [A B]. destruct n.
    + exists (fun _=>0),(fun _=>0). split;[intros i;lia|]. split;[intros i;lia|].
      split;[apply early_iff|apply complete_iff];intros i j;lia.
    + exists (head (Nat.min q r)), (tail (Nat.min q r)).
      apply divide;destruct (Nat.min_spec q r) as [[L ->]|[L ->]];nia.
Qed.

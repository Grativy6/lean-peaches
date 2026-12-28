(* Count edits relative to the original numbering i at all offsets i*q+t.
   Retaining r names in every old slot prevents any incoming move there. *)
From Stdlib Require Import List Bool Lia PeanoNat Arith.
Require Import TightSlots PrefixRead.
Import ListNotations.

Definition keep q (f:Word) i :=
  filter (fun t=>f (i*q+t)=?i) (seq 0 q).
Definition fee q f i := q-length (keep q f i).
Fixpoint sum n (f:Word) :=
  match n with 0=>0 | S k=>sum k f+f k end.
Definition cost p q f := sum p (fee q f).

Lemma member q f i t : In t (keep q f i) <-> t<q /\ f (i*q+t)=i.
Proof. unfold keep. rewrite filter_In,in_seq,Nat.eqb_eq;lia. Qed.
Lemma unique_on (g:Word) xs :
   NoDup xs -> (forall i j,In i xs -> In j xs -> g i=g j -> i=j) -> NoDup (map g xs).
Proof.
  intro D. induction D as [|x xs N D IH];intro H;[constructor|].
  cbn. constructor.
  - intro M. apply in_map_iff in M as [i [E X]].
    specialize (H i x (or_intror X) (or_introl eq_refl) E). congruence.
  - apply IH. intros i j I J. apply H;now right.
Qed.

Definition tags q f (g:Word) i := map (fun t=>g (i*q+t)) (keep q f i).
Lemma clean p q s r f g i :
   works (p*q) q s r f g -> i<p ->
   NoDup (tags q f g i) /\ incl (tags q f g i) (seq 0 r).
Proof.
  intros [_ [R [_ read]]] I. pose proof (proj1 (complete_iff _ _ _) read) as H. split.
  - apply unique_on;[apply NoDup_filter,seq_NoDup|].
    intros t u T U E. apply member in T,U.
    pose proof (H _ _ (inside p q i t I (proj1 T)) (inside p q i u I (proj1 U))
      (eq_trans (proj2 T) (eq_sym (proj2 U))) E).
    lia.
  - intros x A. apply in_map_iff in A as [t [<- T]]. apply member in T.
    apply in_seq. specialize (R _ (inside _ _ _ _ I (proj1 T)));lia.
Qed.
Lemma local_cap p q s r f g i :
  works (p*q) q s r f g -> i<p -> length (keep q f i)<=r.
Proof.
  intros W I. destruct (clean _ _ _ _ _ _ _ W I) as [D S].
  pose proof (NoDup_incl_length D S). unfold tags in *. rewrite length_map,length_seq in H. exact H.
Qed.
Lemma paid p q s r f g i :
  works (p*q) q s r f g -> i<p -> length (keep q f i)=r ->
  forall j t,j<p -> t<q -> f (j*q+t)=i -> j=i.
Proof.
  intros W I F j t J T E. destruct (clean _ _ _ _ _ _ _ W I) as [D S].
  destruct W as [_ [R [_ read]]]. pose proof (proj1 (complete_iff _ _ _) read) as H.
  assert (Y : In (g (j*q+t)) (tags q f g i)).
  { destruct (in_dec Nat.eq_dec (g (j*q+t)) (tags q f g i)) as [A|A];[easy|].
    assert (Z: NoDup (g (j*q+t)::tags q f g i)) by (constructor;easy).
    assert (K: incl (g (j*q+t)::tags q f g i) (seq 0 r)).
    { intros x [<- |X];[|apply S;easy].
      specialize (R _ (inside p q _ _ J T)). apply in_seq;lia. }
    pose proof (NoDup_incl_length Z K) as L. cbn [length] in L.
    unfold tags in L. rewrite length_map,length_seq in L;lia. }
  apply in_map_iff in Y as [b [A B]]. apply member in B.
  pose proof (H _ _ (inside p q _ _ I (proj1 B)) (inside p q _ _ J T)
      (eq_trans (proj2 B) (eq_sym E)) A).
  destruct (Nat.lt_trichotomy i j) as [L|[L|L]];nia.
Qed.

Lemma tally n (h:Word) d : (forall i,i<n -> d<=h i) ->
 n*d<=sum n h /\ (sum n h<=n*d -> forall i,i<n -> h i=d).
Proof.
  induction n;intro H;[split;[cbn;lia|intros;lia]|].
  destruct (IHn ltac:(intros;apply H;lia)) as [A B].
  specialize (H n ltac:(lia)). cbn [sum]. rewrite Nat.mul_succ_l. split;[lia|].
  intros U i I. destruct (Nat.eq_dec i n);[subst;lia|apply B;lia].
Qed.

Theorem edits p q s r f g : works (p*q) q s r f g -> p*(q-r)<=cost p q f.
Proof.
  intro W. apply (tally p (fee q f) (q-r)). intros i I.
  specialize (local_cap _ _ _ _ _ _ _ W I). unfold fee;lia.
Qed.

Lemma changed p q s r f g :
   works (p*q) q s r f g -> r<q -> cost p q f<=p*(q-r) ->
   forall i,i<p -> exists t,t<q /\ p<=f (i*q+t).
Proof.
  intros W L K i I.
  assert (E : forall j,j<p -> length (keep q f j)=r).
  { assert (B : forall t,t<p -> q-r<=fee q f t).
    { intros t T. unfold fee;pose proof (local_cap _ _ _ _ _ _ _ W T);lia. }
    intros j J. pose proof (proj2 (tally p _ _ B) K j J) as D. unfold fee in D;lia. }
  destruct (find (fun t=> negb (f (i*q+t)=?i)) (seq 0 q)) as [t|] eqn:X.
  - apply find_some in X as [T A]. apply in_seq in T.
    rewrite negb_true_iff,Nat.eqb_neq in A. exists t;split;[lia|].
    destruct (lt_dec (f (i*q+t)) p) as [F|F];[|lia].
    pose proof (paid _ _ _ _ _ _ _ W F (E _ F) i t I ltac:(lia) eq_refl);lia.
  - assert (S : incl (seq 0 q) (keep q f i)).
    { intros t T. apply member. pose proof (find_none _ _ X t T) as F.
      cbn beta in F. rewrite negb_false_iff,Nat.eqb_eq in F. apply in_seq in T;lia. }
    pose proof (NoDup_incl_length (seq_NoDup _ _) S) as B. rewrite length_seq,E in B by easy. lia.
Qed.
Definition outsider p q (f:Word) i :=
  match find (fun t=>p<=?f (i*q+t)) (seq 0 q) with Some t=>t | None=>0 end.
Lemma outside p q f i :
   (exists t,t<q /\ p<=f (i*q+t)) ->
   outsider p q f i<q /\ p<=f (i*q+outsider p q f i).
Proof.
  intros [t [T A]]. unfold outsider. destruct (find _ _) eqn:X.
  - apply find_some in X as [U H]. apply in_seq in U. apply Nat.leb_le in H. split;[lia|easy].
  - pose proof (find_none _ _ X t ltac:(apply in_seq;lia)) as D. cbn beta in D. rewrite Nat.leb_gt in D;lia.
Qed.

Theorem spares p q s r f g :
  works (p*q) q s r f g -> r<q -> cost p q f<=p*(q-r) -> p+(p+1)/2<=s.
Proof.
  intros W L K. pose proof (changed p q s r f g W L K) as C.
  destruct W as [F [_ [A _]]]. apply early_iff in A.
  set (sz:=(p+1)/2).
  set (a:=fun i=>2*i*q+outsider p q f (2*i)).
  assert (M : forall i,i<sz -> 2*i<p).
  { unfold sz. pose proof (Nat.div_mod (p+1) 2 ltac:(lia));lia. }
  assert (E : forall i,i<sz -> a i<p*q /\ p<=f (a i) /\ f (a i)<s).
  { intros i I. destruct (outside _ _ _ _ (C _ (M _ I))) as [T H].
    pose proof (inside _ _ _ _ (M _ I) T) as U. specialize (F _ U);unfold a;easy. }
  assert (num : sz<=s-p).
  { apply (fit _ _ (fun i=>f (a i)-p)).
    - intros i I;specialize (E i I);lia.
    - intros i j I J R.
      destruct (E _ I) as [X [U V]], (E _ J) as [Y [B D]].
      assert (N : f (a i)=f (a j)) by lia.
      assert (step : forall i j,i<sz -> j<sz -> i<j -> a i+q<=a j).
      { intros x y h k e. destruct (outside _ _ _ _ (C _ (M _ h))) as [T _].
        unfold a;nia. }
      destruct (Nat.lt_trichotomy i j) as [O|[O|O]];[|easy|].
      + specialize (step i j I J O). specialize (A _ _ X Y ltac:(lia) N);lia.
      + specialize (step j i J I O). specialize (A _ _ Y X ltac:(lia) (eq_sym N));lia. }
  destruct p as [|p];[unfold sz in *;cbn;lia|].
  assert (0<sz) by (unfold sz;pose proof (Nat.mod_upper_bound (S p+1) 2 ltac:(lia));
                     pose proof (Nat.div_mod (S p+1) 2 ltac:(lia));lia). unfold sz in *;lia.
Qed.

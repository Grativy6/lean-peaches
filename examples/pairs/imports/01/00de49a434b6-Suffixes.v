(* A suffix of length 0 is the unique empty word, if any row qualifies.
   Suffixes of length S l are a disjoint union according to their low bit.
   The inductive definition does not need a decision oracle for unbounded rows. *)
From Stdlib Require Import ZArith Arith Lia List.
Require Import PolynomialRows SplitRows OddSteps.
Import ListNotations.
Open Scope nat_scope.

Inductive size : nat -> (nat->Prop) -> nat -> Prop :=
| empty (P:nat->Prop) : (forall i,~P i) -> size 0 P 0
| unit (P:nat->Prop) : (exists i,P i) -> size 0 P 1
| join (P:nat->Prop) l a b : size l (fun i=>P (2*i)) a ->
    size l (fun i=>P (1+2*i)) b -> size (S l) P (a+b).

Lemma unique l P u v : size l P u -> size l P v -> u=v.
Proof.
  intros E. revert v. induction E as [P H|P H|P l a b A I B J];intros v T;
    inversion T;subst;auto.
  - destruct H0 as [i X];exact (False_rect _ (H i X)).
  - destruct H as [i X];exfalso;apply (H0 i);assumption.
Qed.
Lemma change_pred l P a : size l P a -> forall Q:nat->Prop,
    (forall i,P i <-> Q i) -> size l Q a.
Proof.
  intro T. induction T as [P H|P H|P l a b A I B J];intros Q E.
  - apply empty. intros i X. apply (H i);now apply E.
  - destruct H as [i X]. apply unit. exists i;now apply E.
  - apply join;[apply I|apply J];intro i;apply E.
Qed.
Lemma every l (P:nat->Prop) N : (forall i,N<=i -> P i) -> size l P (2^l).
Proof.
  revert P. induction l;intros P H.
  - apply unit. exists N;apply H;lia.
  - replace (2^(S l)) with (2^l+2^l) by (rewrite Nat.pow_succ_r by lia;lia).
    apply join;apply IHl;intros i E;apply H;lia.
Qed.
Lemma none l (P:nat->Prop) : (forall i,~P i) -> size l P 0.
Proof.
  revert P. induction l;intros P T;[now apply empty|].
  change (size (S l) P (0+0)). apply join;apply IHl;auto.
Qed.

Definition merge l a b := match l with O=>Nat.min 1 (a+b) | S _=>a+b end.
Lemma split_size (P:nat->Prop) l a b :
    size (Nat.pred l) (fun i=>P (2*i)) a ->
    size (Nat.pred l) (fun i=>P (1+2*i)) b ->
    size l P (merge l a b).
Proof.
  destruct l as [|l];[|apply join]. cbn [Nat.pred]. intros A B.
  inversion A as [? L|? L|];subst;inversion B as [? R|? R|];subst;cbn [merge].
  - apply empty. intros i X. pose proof (Nat.div_mod i 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound i 2 ltac:(lia)).
    destruct (Nat.eq_dec (i mod 2) 0).
    + replace i with (2*(i/2)) in X by lia. exact (L (i/2) X).
    + replace i with (1+2*(i/2)) in X by lia. exact (R (i/2) X).
  - destruct R as [i X]. apply unit. now exists (1+2*i).
  - destruct L as [i X]. apply unit. now exists (2*i).
  - destruct L as [i X]. apply unit. now exists (2*i).
Qed.

Definition keep f d n x := n<=x /\ (bits d | f (Z.of_nat x))%Z.
Definition tally f d l m := forall n,size l (keep f d n) m.

Lemma join_both f d l a b :
  tally (side 0 f) d (Nat.pred l) a -> tally (side 1 f) d (Nat.pred l) b ->
  tally f d l (merge l a b).
Proof.
  intros L R n. apply split_size.
  - apply (change_pred _ _ _ (L ((n+1)/2))). intro x.
    unfold keep,side. rewrite Nat2Z.inj_mul,Z.add_0_l.
    pose proof (Nat.div_mod (n+1) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (n+1) 2 ltac:(lia)).
    split;intros [E X];split;[lia|exact X|lia|exact X].
  - apply (change_pred _ _ _ (R (n/2))). intro x.
    unfold keep,side. rewrite Nat2Z.inj_add,Nat2Z.inj_mul.
    pose proof (Nat.div_mod n 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound n 2 ltac:(lia)).
    split;intros [E X];split;[lia|exact X|lia|exact X].
Qed.

Lemma tally_ext f g d l c : (forall x,g x=f x) -> tally f d l c -> tally g d l c.
Proof.
  intros T D n. apply (change_pred _ _ _ (D n)). intro x. unfold keep. now rewrite T.
Qed.
Lemma full f d l : (forall x,(bits d|f x)%Z) -> tally f d l (2^l).
Proof.
  intros H n. apply (every _ _ n). intros x X. split;auto.
Qed.
Lemma vanish f d l s : flat_at s f -> s<d -> tally f d l 0.
Proof.
  intros A E n. apply none. intros x [_ D].
  pose proof (flat_drop _ _ _ A E (Z.of_nat x)) as Z.
  rewrite (lit _ _ D) in Z. discriminate.
Qed.

Lemma many l r e f : live_at e f -> tally f (r+e) l (2^(l-r)).
Proof.
  revert l e f. induction r;intros l e f H.
  - rewrite Nat.sub_0_r. apply full. now apply full_live.
  - assert (E:S r+e=r+S e) by lia.
    destruct (split_cell _ _ H) as [[A B]|[A B]].
    + specialize (IHr (Nat.pred l) _ _ A).
      rewrite <-E in IHr.
      pose proof (join_both f _ l _ _ IHr (vanish _ (S r+e) _ _ B ltac:(lia))) as V.
      unfold merge in V. rewrite Nat.add_0_r in V. destruct l;cbn [merge Nat.pred] in V.
      * replace (0-r) with 0 in V by lia. exact V.
      * replace (S l-S r) with (l-r) by lia. exact V.
    + specialize (IHr (Nat.pred l) _ _ B).
      rewrite <-E in IHr.
      pose proof (join_both f _ l _ _ (vanish _ (S r+e) _ _ A ltac:(lia)) IHr) as V.
      unfold merge in V. rewrite Nat.add_0_l in V. destruct l;cbn [merge Nat.pred] in V.
      * replace (0-r) with 0 in V by lia. exact V.
      * replace (S l-S r) with (l-r) by lia. exact V.
Qed.

Lemma separate (q:nat->nat) xs :
   (forall a b,q a=q b->a=b) -> NoDup xs -> NoDup (map q xs).
Proof.
  intros Q T. induction T;cbn [map];constructor;auto.
  intro E. apply in_map_iff in E. destruct E as [y [Y I]]. apply Q in Y. subst. contradiction.
Qed.
Lemma digit i x l : i<2 -> (i+2*x) mod 2^(S l)=i+2*(x mod 2^l).
Proof.
  intro J. assert (P:2^l<>0) by (apply Nat.pow_nonzero;lia).
  pose proof (Nat.mod_upper_bound x _ P). rewrite Nat.pow_succ_r by lia.
  symmetry. apply (Nat.mod_unique _ _ (x/2^l));[lia|].
  pose proof (Nat.div_mod x _ P). rewrite <-Nat.mul_assoc. lia.
Qed.

(* Link the inductive count to precisely the ordinary low residues. *)
Theorem listed l P u : size l P u ->
   exists xs:list nat, length xs=u /\ NoDup xs /\
     forall r, In r xs <-> exists x,P x /\ x mod 2^l=r.
Proof.
  intro D. induction D as [P T|P [i H]|P l a b L [xs [X [N I]]] R [ys [Y [M J]]]].
  - exists []. split;[easy|]. split;[constructor|].
    intros r. split;[easy|intros [x [U _]];exact (T x U)].
  - exists [0]. split;[easy|]. split;[constructor;[easy|constructor]|].
    intro r. change (0=r \/ False <-> exists x,P x /\ x mod 1=r).
    split;[intros [<-|E];[exists i;rewrite Nat.mod_1_r;auto|easy]|].
    intros [x [_ <-]]. now rewrite Nat.mod_1_r;left.
  - exists (map (fun i=>2*i) xs ++ map (fun i=>1+2*i) ys).
    split;[now rewrite length_app,!length_map,X,Y|]. split.
    + apply NoDup_app;[apply separate;[intros;lia|exact N]|apply separate;[intros;lia|exact M]|].
      intros i U V. rewrite in_map_iff in U,V. destruct U as [x [A _]],V as [y [B _]]. lia.
    + intro r. rewrite in_app_iff,!in_map_iff. split.
      * intros [[x [<- U]]|[y [<- V]]].
        -- apply I in U. destruct U as [i [H <-]]. exists (2*i). split;[exact H|].
           exact (digit 0 i l ltac:(lia)).
        -- apply J in V. destruct V as [i [H <-]]. exists (1+2*i). split;[exact H|].
           exact (digit 1 i l ltac:(lia)).
      * intros [i [H <-]]. pose proof (Nat.div_mod i 2 ltac:(lia)).
        pose proof (Nat.mod_upper_bound i 2 ltac:(lia)).
        assert (B:exists t,i=2*t \/ i=1+2*t) by (exists (i/2);lia).
        destruct B as [t U].
        destruct U as [->| ->].
        -- left. exists (t mod 2^l). split;[symmetry;apply (digit 0);lia|apply I;now exists t].
        -- right. exists (t mod 2^l). split;[symmetry;apply (digit 1);lia|apply J;now exists t].
Qed.

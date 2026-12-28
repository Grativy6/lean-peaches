From Stdlib Require Import Arith Bool Lia.
Require Import Normalize Crossings Shapes Price SameB.
Definition value (x:bool) :=if x then 1 else 0.
Definition stitches d y e x := exists a b,CheckOffer d (value y) (Pack e (value x)) a b.
Definition checked n g s (date:nat->nat) (x y:Bits) :=
 x n=x 0 /\ date n=date 0 /\ forall i,i<n -> allowed g s i (x i) (y i) /\
  stitches (date i) (y i) (date (S i)) (x (S i)).
Definition joined n g s (date:nat->nat) (x y:Bits) :=
 Draw n g s x /\ (forall i,i<=n -> date i=date 0) /\ forall i,i<n -> y i=x (S i).
Definition witnessed n g s :=
 forall i,i<n -> forall u v,allowed g s i u v ->
   exists date x y,checked n g s date x y /\ x i=u /\ y i=v.
Theorem link d y e x : stitches d y e x <-> d=e /\ y=x.
Proof.
 split.
 - intros [a [b H]]. pose proof (proj1 (proj1 (offer_law d _ e _ a b) H)) as E.
   change (d=e /\ value y=value x) in E. destruct x,y;cbn in *;intuition congruence.
 - intros [<- <-]. exists d,(value y). apply (proj2 (offer_law _ _ _ _ _ _)).
   unfold SameB,both,eqN;auto.
Qed.
Theorem chain_iff n g s date x y : checked n g s date x y <-> joined n g s date x y.
Proof.
 split.
 - intros [C [_ H]].
   assert (step:forall i,i<n -> date i=date (S i) /\ y i=x (S i)).
   { intros i I. apply link. exact (proj2 (H i I)). }
   split.
   + split;[auto|]. intros i I. rewrite <-(proj2 (step i I)). exact (proj1 (H i I)).
   + split.
     * induction i;intro I; [reflexivity|rewrite <-(proj1 (step i I));apply IHi;lia].
     * intros i I. exact (proj2 (step i I)).
 - intros [[C F] [D E]]. split;[auto|]. split;[auto|]. intros i I. rewrite (E i I).
   split;[apply F;auto|]. apply link. rewrite (D i ltac:(lia)),(D (S i) I);auto.
Qed.
Theorem witness_iff n g s : witnessed n g s <-> Supports n g s.
Proof.
 split;intros H i I x y A.
 - destruct (H i I x y A) as [d [u [v [C [U V]]]]].
   apply chain_iff in C as [W [_ E]]. exists u. rewrite <-(E i I);auto.
 - destruct (H i I x y A) as [w [W [U V]]].
   exists (fun _=>0),w,(fun i=>w (S i)). split;[apply chain_iff|];unfold joined;auto.
Qed.
Definition allOpen : Stock:=fun _ _=>true.
Definition sealed : Stock:=fun _ _=>false.
Theorem three n g k : 3<=n -> prefixBit g n=true -> (repairable n g allOpen k <-> 3<=k).
Proof.
 intros N O. rewrite (price n g ltac:(lia) O). split;[intros [[_ H]|[_ H]];lia|].
 intro K. left. split;[exists 0,1,2,false;repeat split;auto;lia|auto].
Qed.
Theorem obstruction n g s : 0<n -> prefixBit g n=true ->
 (witnessed n g s <-> trio n (labels g s) \/ box n (labels g s)).
Proof.
 intros N O. rewrite witness_iff,recode,O,complete_iff by lia. reflexivity.
Qed.

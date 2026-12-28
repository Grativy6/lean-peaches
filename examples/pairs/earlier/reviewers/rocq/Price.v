From Stdlib Require Import Arith Bool Lia List.
Require Import Normalize Crossings Shapes.
Import ListNotations.
Definition Pair:Type:=(nat*bool)%type.
Definition pair_dec (x y:Pair):{x=y}+{x<>y}.
Proof. decide equality; [apply Bool.bool_dec|apply Nat.eq_dec]. Defined.
Definition has (L:list Pair):Stock :=
 fun i x=>if in_dec pair_dec (i,x) L then true else false.
Definition within n (t s:Stock) := forall i,i<n -> forall x,t i x=true -> s i x=true.
Definition atMost n k (s:Stock) := exists L:list Pair,length L<=k /\ within n s (has L).
Definition normalized n s k := exists t,within n t s /\ atMost n k t /\ full n true t.
Definition repairable n g s k := exists t,within n t s /\ atMost n k t /\ Supports n g t.
Lemma has_iff L i x : has L i x=true <-> In (i,x) L.
Proof. unfold has;destruct (in_dec pair_dec (i,x) L);intuition congruence. Qed.
Theorem within_labels n t s g : within n t s -> within n (labels g t) (labels g s).
Proof. intros H i I x E;apply H;auto. Qed.
Theorem cost_labels n k t g : atMost n k t -> atMost n k (labels g t).
Proof.
 intros [L [D W]].
 exists (map (fun z=>(fst z,xorb (snd z) (prefixBit g (fst z)))) L).
 split;[rewrite length_map;assumption|].
 intros i I x E. apply has_iff. apply in_map_iff. exists (i,xorb x (prefixBit g i)).
 split;[cbn;rewrite twice;auto|]. apply has_iff; apply W;auto.
Qed.
Theorem carried n g s k : prefixBit g n=true ->
 (repairable n g s k <-> normalized n (labels g s) k).
Proof.
 intro O. split.
 - intros [u [X [Y Z]]]. rewrite recode,O in Z.
   exists (labels g u). split;[apply within_labels;auto|]. split;[apply cost_labels;auto|auto].
 - intros [u [X [Y Z]]]. exists (labels g u). split.
   + intros i I x E. pose proof (within_labels _ _ _ g X i I x E) as T. rewrite label_undo in T. auto.
   + split;[apply cost_labels;auto|]. rewrite recode,O.
     intros i I x y E. unfold lets in E. rewrite label_undo in E.
     destruct (Z i I x y E) as [w [[T H] [U V]]].
     exists w. split; [split;[exact T|]|auto].
     intros j J. unfold lets. rewrite label_undo. exact (H j J).
Qed.
Lemma trio_bound n t s k : trio n t -> within n t s -> atMost n k t ->
 trio n s /\ 3<=k.
Proof.
 intros [a [b [c [u [L [R [C [X [Y Z]]]]]]]]] P [M [D W]].
 pose proof (W a ltac:(lia) u X) as A. apply has_iff in A.
 pose proof (W b ltac:(lia) _ Y) as B. apply has_iff in B.
 pose proof (W c C u Z) as E. apply has_iff in E.
 split.
 - exists a,b,c,u. repeat split;auto;apply P;auto;lia.
 - set (xs:=[(a,u);(b,negb u);(c,u)]).
   assert (a<>b) by lia. assert (a<>c) by lia. assert (b<>c) by lia.
   assert (U:NoDup xs).
   { unfold xs. repeat constructor;cbn;intuition congruence. }
   assert (F:incl xs M) by (intros x I;unfold xs in I;cbn in I;intuition congruence).
   pose proof (NoDup_incl_length U F) as V. exact (Nat.le_trans _ _ _ V D).
Qed.
Lemma box_bound n t s k : box n t -> within n t s -> atMost n k t ->
 box n s /\ 4<=k.
Proof.
 intros [a [b [L [R [[A B] [U V]]]]]] P [M [D W]].
 split.
 - exists a,b. repeat split;auto;apply P;auto;lia.
 - apply (W a ltac:(lia)) in A,B. apply (W b R) in U,V.
   rewrite has_iff in A,B,U,V.
   set (xs:=[(a,false);(a,true);(b,false);(b,true)]).
   assert (a<>b) by lia.
   assert (X:NoDup xs) by (unfold xs;repeat constructor;cbn;intuition congruence).
   assert (F:incl xs M) by (intros x I;unfold xs in I;cbn in I;intuition congruence).
   pose proof (NoDup_incl_length X F) as T. exact (Nat.le_trans _ _ _ T D).
Qed.
Lemma trio_use n s k : trio n s -> 3<=k -> normalized n s k.
Proof.
 intros [a [b [c [u [L [R [C [X [Y Z]]]]]]]]] K.
 set (M:=[(a,u);(b,negb u);(c,u)]).
 exists (has M). split.
 - intros i I v H. apply has_iff in H. unfold M in H. cbn in H. intuition congruence.
 - split; [exists M;split;[assumption|intros i I v H;auto]|].
   apply full_iff;apply trio_ok. exists a,b,c,u. repeat split;auto;apply has_iff;unfold M;cbn;auto.
Qed.
Lemma box_use n s k : box n s -> 4<=k -> normalized n s k.
Proof.
 intros [a [b [L [R [[A B] [U V]]]]]] K.
 set (M:=[(a,false);(a,true);(b,false);(b,true)]).
 exists (has M). split.
 - intros i I v H. apply has_iff in H. unfold M in H. cbn in H. intuition congruence.
 - split; [exists M;split;[assumption|intros i I v H;auto]|].
   apply full_iff;apply box_ok. exists a,b. repeat split;auto;apply has_iff;unfold M;cbn;auto.
Qed.
Theorem price n g : 0<n -> prefixBit g n=true -> forall s k,
 (repairable n g s k <-> (trio n (labels g s) /\ 3<=k) \/ (box n (labels g s) /\ 4<=k)).
Proof.
 intros N O s k. rewrite (carried n g s k O). split.
 - intros [t [P [Q R]]]. apply (complete_iff n t N) in R as [H|H].
   + left. exact (trio_bound _ _ _ _ H P Q).
   + right. exact (box_bound _ _ _ _ H P Q).
 - intros [[H K]|[H K]];[apply trio_use|apply box_use];assumption.
Qed.

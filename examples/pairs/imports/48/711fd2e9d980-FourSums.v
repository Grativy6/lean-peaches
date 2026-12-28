(* Normalize each pole before multiplying. Multiplying by 2^d
   pays for the single pole omitted in a term of the interpolation. *)
From Stdlib Require Import Arith Lia ZArith List Ring.
Require Import PolynomialRows SplitRows ThreeCorners SplitForm FourSites Segment.
Open Scope Z_scope.

Definition cost a d i := height (a-Z.of_nat i) d.
Definition linear a d i := trimmed (a-Z.of_nat i) d.
Fixpoint total a d n :=
 match n with
 | O=>cost a d O | S j=>(cost a d n+total a d j)%nat end.
Fixpoint base_part a d n :=
 match n with
 | O=>linear a d O | S j=>linear a d n*@base_part a d j end.
Definition entry k a d i := weight k i*bits (d-cost a d i).
Fixpoint sum k a d n :=
 match n with
 | O=>C (bits (d-cost a d O))
 | S j=>linear a d n*@sum k a d j +@ C (entry k a d n)*@base_part a d j
 end.

Lemma paid a d i :
  focus a d-@C (Z.of_nat i)=C (bits (cost a d i))*@linear a d i.
Proof.
  unfold cost,linear. rewrite <- (proj2 (raw _ _)). unfold focus. rewrite cminus;ring.
Qed.
Lemma poles_paid a d n :
   poles (S n) (focus a d)=C (bits (total a d n))*@base_part a d n.
Proof.
  induction n.
  - change ((focus a d-@C (Z.of_nat 0))*@C 1=C (bits (cost a d 0))*@linear a d 0).
    rewrite paid;ring.
  - change ((focus a d-@C (Z.of_nat (S n)))*@poles (S n) (focus a d)=
      C (bits (cost a d (S n)+total a d n))*@(linear a d (S n)*@base_part a d n)).
    rewrite paid,IHn,concat,ctimes;ring.
Qed.

Lemma split_cost a d i :
   bits d=bits (cost a d i)*bits (d-cost a d i).
Proof.
  rewrite <-concat. replace (cost a d i+(d-cost a d i))%nat with d by
    (unfold cost;pose proof (low_height (a-Z.of_nat i) d);lia). reflexivity.
Qed.
Lemma normalized k a d n :
    C (bits d)*@part k n (focus a d) = C (bits (total a d n))*@sum k a d n.
Proof.
  induction n as [|i I].
  - change (C (bits d)*@C 1=C (bits (cost a d O))*@C (bits (d-cost a d O))).
    rewrite (split_cost a d 0) at 1;rewrite ctimes;ring.
  - cbn [part total sum]. rewrite paid,poles_paid,concat,ctimes.
    rewrite (Rmul_comm ringE), (Rdistr_l ringE).
    replace ((C (bits (cost a d (S i)))*@linear a d (S i)*@part k i (focus a d))*@C (bits d))
      with ((C (bits (cost a d (S i)))*@linear a d (S i))*@
       (C (bits d)*@part k i (focus a d))) by ring.
    rewrite I. unfold entry.
    rewrite (split_cost a d (S i)) at 1.
    rewrite !ctimes;ring.
Qed.

Lemma total_balanced k a d : rule (fun x j=>total x j k) a d.
Proof.
  unfold rule. induction k as [|k I].
  - cbn [total]. unfold cost.
    replace (a+bits (S d)-Z.of_nat 0) with (a-Z.of_nat 0+bits (S d)) by ring.
    apply balance.
  - cbn [total]. unfold cost.
    replace (a+bits (S d)-Z.of_nat (S k)) with (a-Z.of_nat (S k)+bits (S d)) by ring.
    pose proof (balance (a-Z.of_nat (S k)) d). lia.
Qed.

Lemma drop_scale d z v : layer v (C (bits d)*@z) ->
   (d<=v)%nat /\ layer (v-d) z.
Proof.
  intro H. assert (L:(d<=v)%nat).
  { destruct (le_dec d v);[assumption|exfalso].
    apply (proj2 (layer_exact _ _ H)). apply (high_down _ d);[lia|now exists z]. }
  split;[exact L|]. destruct H as [w [U H]].
  exists w. split;[exact U|]. apply (cancelE (bits d) _ _ (nonzero _)).
  rewrite H,(Rmul_assoc ringE),<-ctimes,<-concat. now replace (d+(v-d))%nat with v by lia.
Qed.

Definition measured k a d h := layer h (sum k a d k).
Lemma actual k a d h : measured k a d h ->
   (d<=total a d k+h)%nat /\ layer (total a d k+h-d) (amount k (focus a d)).
Proof.
  intro H. pose proof (product _ _ _ _ (base (total a d k)) H) as P.
  rewrite <-normalized in P. destruct (drop_scale _ _ _ P) as [U T].
  exact (conj U (read_back _ _ _ T)).
Qed.

Theorem four_checks k a d i j l r :
  (0<k)%nat ->
  measured k a d i -> measured k a (S d) j -> measured k a (S (S d)) l ->
  measured k (a+bits (S d)) (S (S d)) r ->
  (3*j+1<>i+l+r)%nat -> shortage k.
Proof.
  intros K P Q L R X.
  destruct (actual _ _ _ _ P) as [p A].
  destruct (actual _ _ _ _ Q) as [q B].
  destruct (actual _ _ _ _ L) as [u U].
  destruct (actual _ _ _ _ R) as [v V].
  apply (obstruction k (amount k) a d K (amount_form k) (fun n=>amount_at _ _)).
  pose proof (total_balanced k a d) as T. unfold rule in T.
  do 4 eexists. split;[exact A|]. split;[exact B|].
  split;[exact U|]. split;[exact V|]. lia.
Qed.

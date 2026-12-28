(* Exact counts at every precision, including a cut deeper than the input. *)
From Stdlib Require Import List ZArith Lia PeanoNat.
Require Import PolynomialRows SplitRows AffineRows OddSteps.
Require RowScale.
Import ListNotations.
Open Scope Z_scope.

Fixpoint read (height b:nat) (t:tree) : Z :=
  match t with
  | flat e=>if Nat.leb b e then bits height else 0
  | live e=>bits (height-(b-e))
  | fork s u=>
     match height with
     | O=>read O b s
     | S j=>read j b s+read j b u
     end
  end.
Lemma count_ext h t f g : (forall x,f x=g x) -> count h t f=count h t g.
Proof.
  unfold count. generalize (2^h)%nat. intros n E.
  induction n;[easy|]. cbn [visits]. now rewrite IHn,E.
Qed.

Lemma twins h t (z:bool) p :
    count h t (side (if z then 1 else 0) (value p))=count h t (value (twin z p)).
Proof. apply count_ext. intro x. unfold side. now rewrite twin_value. Qed.

Theorem tree_count w p b t : forall q d, fits w p d q t=true ->
   count (p+b-d) (w+b) (value q)=read (p+b-d) b t.
Proof.
  induction t as [e|e|l L r R];intros q d T.
  - destruct q as [|a q];[discriminate|]. cbn [fits] in T.
    apply Bool.andb_true_iff in T. destruct T as [A B].
    rewrite (flat_formula _ _ _ _ (flat_value _ _ _ A B)).
    cbn [read]. destruct (Nat.leb (w+b) (w+e)) eqn:J,(Nat.leb b e) eqn:K;
      try reflexivity;(apply Nat.leb_le in J || apply Nat.leb_gt in J); (apply Nat.leb_le in K || apply Nat.leb_gt in K);lia.
  - destruct q as [|a [|c q]];try discriminate. cbn [fits] in T.
    rewrite !Bool.andb_true_iff,Nat.leb_le in T. destruct T as [[[D A] B] C].
    rewrite (live_formula (p+b-d) (w+e) (w+b) _ (live_value _ _ _ _ A B C) ltac:(lia)).
    cbn [read]. replace (w+b-(w+e))%nat with (b-e)%nat by lia. reflexivity.
  - cbn [fits] in T. apply Bool.andb_true_iff in T. destruct T as [A B].
    specialize (L _ _ A). specialize (R _ _ B).
    destruct (p+b-d)%nat eqn:H.
    + replace (p+b-S d)%nat with O in L by lia. cbn [read]. rewrite <-L,<-twins.
      change (0+lamp (w+b) (value q 0) = 0+lamp (w+b) (value q (0+2*0))). reflexivity.
    + replace (p+b-S d)%nat with n in L,R by lia.
      rewrite split_count,(twins _ _ false),(twins _ _ true). cbn [read]. now rewrite L,R.
Qed.

(* The model counts positions directly against the ordinary Pascal sum.
   This formula is never evaluated over an enormous interval. *)
Fixpoint total_rows (k b m:nat) : nat :=
  match m with
  | O=>O
  | S i=> (total_rows k b i +
      if Nat.eqb (RowScale.ways i k mod 2^b) 0 then 1 else 0)%nat
  end.
Definition seen k b := total_rows k b (2^(Nat.log2 k+b)).

Lemma same_lamp k b w i : (exists t,fact k=bits w*(2*t+1)) ->
   lamp (w+b) (poly k (Z.of_nat i))=
   Z.of_nat (if Nat.eqb (RowScale.ways i k mod 2^b) 0 then 1 else 0).
Proof.
  intros [t T]. rewrite poly_eq,T. set (a:=RowScale.ways i k).
  assert (M: (bits (w+b) | bits w*(2*t+1)*Z.of_nat a) <-> (a mod 2^b=0)%nat).
  { rewrite concat. split.
    - intros [j J]. apply Nat2Z.inj.
      rewrite Nat2Z.inj_mod,Nat2Z.inj_pow.
      change (Z.of_nat a mod bits b=0). apply Z.mod_divide;[apply nonzero|].
      apply (discard _ t). exists j.
      apply (proj1 (Z.mul_cancel_l _ _ (bits w) (nonzero w))).
      rewrite Z.mul_assoc,J. ring.
    - intro H. apply (f_equal Z.of_nat) in H. rewrite Nat2Z.inj_mod,Nat2Z.inj_pow in H.
      change (Z.of_nat a mod bits b=0) in H.
      apply Z.mod_divide in H;[|apply nonzero]. destruct H as [j ->].
      exists ((2*t+1)*j);ring. }
  destruct (Nat.eqb (a mod 2^b) 0) eqn:R.
  - apply Nat.eqb_eq in R. apply lit. now apply M.
  - apply Nat.eqb_neq in R. apply dark. intro D. apply R. now apply M.
Qed.

Lemma counted k b w m : (exists t,fact k=bits w*(2*t+1)) ->
   Z.of_nat (total_rows k b m)=visits m (w+b) (poly k).
Proof.
  intro F. induction m;[easy|]. cbn [total_rows visits].
  rewrite Nat2Z.inj_add,IHm,(same_lamp k b w m F). reflexivity.
Qed.

Theorem exact_read k w p t :
   verify k w p t=true ->
   Nat.log2 k=p ->
   (exists u,fact k=bits w*(2*u+1)) ->
   forall b,Z.of_nat (seen k b)=read (p+b) b t.
Proof.
  intros T J F b. unfold seen. rewrite J,(counted k b w _ F).
  pose proof (tree_count w p b t _ _ T) as H. rewrite Nat.sub_0_r in H.
  rewrite <-H. apply count_ext. intro x. symmetry. exact (proj2 (value_pair k x)).
Qed.

Fixpoint settled (height b:nat) (t:tree) {struct t} :=
  match t with
  | flat e=>Nat.ltb e b
  | live e=>Nat.leb e b
  | fork l r=> match height with
      | O=>false
      | S h=>(settled h b l && settled h b r)%bool
      end
  end.

Lemma late t b h : settled h b t=true -> forall j,read (h+j) (b+j) t=read h b t.
Proof.
  revert h. induction t as [e|e|l L r R];intros h T j;cbn [settled] in T.
  - apply Nat.ltb_lt in T. cbn [read].
    rewrite (proj2 (Nat.leb_gt b e) T),(proj2 (Nat.leb_gt (b+j) e) ltac:(lia));easy.
  - apply Nat.leb_le in T. cbn [read]. f_equal;lia.
  - destruct h;[discriminate|]. apply Bool.andb_true_iff in T. destruct T as [A B].
    cbn [read Nat.add]. now rewrite (L h A j),(R h B j).
Qed.

Definition model (k m:nat) (xs:list Z) := forall b,
  Z.of_nat (seen k b)=nth (Nat.min b m) xs 0.
Definition audit p m xs t :=
  (settled (p+m) m t &&
    forallb (fun b=>read (p+b) b t =? nth b xs 0) (seq O (S m)))%bool.
Theorem certify k w p m t xs :
    verify k w p t=true -> Nat.log2 k=p ->
    (exists u,fact k=bits w*(2*u+1)) ->
    audit p m xs t=true -> model k m xs.
Proof.
  intros T K F H b. rewrite (exact_read _ _ _ _ T K F).
  unfold audit in H. rewrite Bool.andb_true_iff,forallb_forall in H.
  destruct H as [A B].
  assert (J:forall i,(i<=m)%nat -> read (p+i) i t=nth i xs 0).
  { intros i L. apply Z.eqb_eq,B,in_seq. lia. }
  destruct (le_dec b m) as [D|D].
  - rewrite Nat.min_l by lia. now apply J.
  - rewrite Nat.min_r by lia. rewrite <- (J m ltac:(lia)).
    pose proof (late _ _ _ A (b-m)) as V.
    replace (p+m+(b-m))%nat with (p+b)%nat in V by lia.
    replace (m+(b-m))%nat with b in V by lia. exact V.
Qed.

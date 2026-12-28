(* Executable certificates. The verified fast binomial expression
   uses i falling factors, regardless of the number of allowances. *)
From Stdlib Require Import Arith Lia List ZArith Bool.
Require Import ThreeCorners PolynomialRows SplitRows FourSites Segment FourSums ScanWidth.
Require ShortPrice FlatRoster.
Import ListNotations.
Open Scope Z_scope.

Definition bin b i := falling i (Z.of_nat b)/fact i.
Lemma bin_ok b i : bin b i=Z.of_nat (FlatRoster.bin b i).
Proof.
  unfold bin. rewrite fall_eq,Z.mul_comm,Z.div_mul;[reflexivity|].
  rewrite <-fac_value. pose proof (ShortPrice.positive i);lia.
Qed.
Definition digit b a d i :=
   phase i*bits i*bin b i*bits (d-cost a d i).
Fixpoint ahead b a d c : E*E :=
  match c with
  | O => (C (bits (d-cost a d O)),linear a d O)
  | S i =>
    let '(v,p):=ahead b a d i in
    let l:=linear a d c in
    (l*@v+@C (digit b a d c)*@p,l*@p)
  end.
Lemma agree b a d c : ahead b a d c=(sum b a d c,base_part a d c).
Proof.
  induction c;[reflexivity|]. cbn [ahead]. rewrite IHc. unfold digit.
  rewrite bin_ok;reflexivity.
Qed.

Definition deep t z := (x0 z mod bits t=?0) && (x1 z mod bits t=?0).
Lemma deep_ok t z : deep t z=true <-> high t z.
Proof.
  unfold deep;rewrite Bool.andb_true_iff,!Z.eqb_eq,high_iff,!Z.mod_divide by apply nonzero. tauto.
Qed.
Definition safe e a d h i := Nat.leb (Nat.log2 i) e &&
    Nat.leb (S h) (i+(d-cost a d i)+(e-Nat.log2 i)).
Definition seen b e a d h :=
  let value:=fst (ahead b a d h) in
  Nat.leb h b && forallb (safe e a d h) (seq 1 h) &&
    deep h value && negb (deep (S h) value).
Lemma seen_ok k b e a d h : ending k b e -> seen b e a d h=true -> measured k a d h.
Proof.
  intros E H. unfold seen in H. rewrite agree in H. cbn [fst] in H.
  rewrite !Bool.andb_true_iff,forallb_forall,Nat.leb_le,Bool.negb_true_iff in H.
  destruct H as [[[B U] T] V].
  apply (transfer k b a d h e E B).
  - intros i I. specialize (U i ltac:(apply in_seq;lia)).
    unfold safe in U. now rewrite Bool.andb_true_iff,!Nat.leb_le in U.
  - apply split_layer;[now apply deep_ok|intro G;apply deep_ok in G;congruence].
Qed.

Record Stamp := mark {
  residue:nat; width:nat; address:Z; step:nat;
  parent:nat; here:nat; leftChild:nat; rightChild:nat
}.
Definition passes s :=
  let b:=residue s in let e:=width s in let a:=address s in let d:=step s in
    Nat.ltb 0 b &&
    negb (Nat.eqb (3*here s+1) (parent s+leftChild s+rightChild s)) &&
    seen b e a d (parent s) && seen b e a (S d) (here s) &&
    seen b e a (S (S d)) (leftChild s) &&
    seen b e (a+bits (S d)) (S (S d)) (rightChild s).
Theorem stamp_ok s k : passes s=true -> ending k (residue s) (width s) -> shortage k.
Proof.
  unfold passes. rewrite !Bool.andb_true_iff,Bool.negb_true_iff,Nat.eqb_neq,Nat.ltb_lt.
  intros [[[[[P X] U] V] L] R] E.
  assert (K:(0<k)%nat) by (destruct E as [u H];lia).
  exact (four_checks _ _ _ _ _ _ _ K (seen_ok _ _ _ _ _ _ E U)
      (seen_ok _ _ _ _ _ _ E V) (seen_ok _ _ _ _ _ _ E L)
      (seen_ok _ _ _ _ _ _ E R) X).
Qed.

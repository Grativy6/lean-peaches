(* The Gen 1 centered polynomial, with coefficients in descending
   degree order. Each adjacent pair of falling factors costs 1-t^2
   modulo four, for every m, where t tracks the coefficient index. *)
From Stdlib Require Import ZArith Arith Lia.
Require Import SeriesHead.
Open Scope Z_scope.

Definition off (k i:nat) := Z.of_nat k-3-2*Z.of_nat i.
Fixpoint falling (k j:nat) : seq :=
  match j with
  | O=>one
  | S i=> fun n=>match n with O=>1
    | S h=>falling k i (S h)+off k i*falling k i h end
  end.
Fixpoint terms (k j:nat) : seq :=
  match j with
  | O=>one
  | S i=> fun n=>match n with O=>1
    | S h=>falling k (S i) (S h)+2*Z.of_nat (S i)*terms k i h end
  end.
Definition coeff m := terms (2*m)%nat (2*m)%nat.
Definition block (c:Z) (n:nat) := match n with O=>1 | S (S O)=> -c | _=>0 end.
Definition behind (p:seq) (n:nat) := match n with S (S i)=>p i | _=>0 end.

Lemma first_fall k j : falling k j O=1.
Proof. destruct j;easy. Qed.
Lemma first m : coeff m O=1.
Proof. unfold coeff;destruct (2*m)%nat;easy. Qed.
Lemma block_mul c (p:seq) n : mul (block c) p n=p n-c*behind p n.
Proof.
  assert (T:forall j,mul (tl (tl (block c))) p j= -c*p j).
  { intro j. rewrite comm.
    replace (-c*p j) with (mul (scale (-c) one) p j) by (rewrite scaled,comm,id1;easy).
    rewrite comm. apply head_eq;[intros [|i] H;unfold tl,block,scale,one;ring|easy]. }
  destruct n as [|[|n]].
  - rewrite zero. unfold block,behind;ring.
  - rewrite succ,zero. unfold tl,block,behind;ring.
  - rewrite !succ,T. unfold tl,block,behind;ring.
Qed.
Lemma lower m : same4 (coeff m) (falling (2*m) (2*m)).
Proof.
  intros [|n].
  - rewrite first,first_fall,Z.sub_diag. apply Z.divide_0_r.
  - unfold coeff. remember (2*m)%nat as j eqn:J. destruct j.
    + rewrite Z.sub_diag;apply Z.divide_0_r.
    + cbn [terms]. exists (Z.of_nat m*terms (S j) j n).
      assert (A:Z.of_nat (S j)=2*Z.of_nat m) by lia. rewrite A;ring.
Qed.
Lemma adjacent m j :
  same4 (falling (2*m) (S (S j))) (mul (block 1) (falling (2*m) j)).
Proof.
  intro n. rewrite block_mul.
  set (p:=falling (2*m) j).
  set (x:=Z.of_nat m-2-Z.of_nat j).
  assert (A:off (2*m) j=2*x+1) by (unfold off,x;lia).
  assert (B:off (2*m) (S j)=2*x-1) by (unfold off,x;lia).
  destruct n as [|[|i]].
  - rewrite !first_fall. change (4 | 1-(p O-1*0)). unfold p. rewrite first_fall. exists 0;ring.
  - cbn [falling behind]. rewrite A,B,first_fall. unfold p. exists x;ring.
  - cbn [falling behind]. rewrite A,B. fold p.
    exists (x*p (S i)+x*x*p i). ring.
Qed.

Fixpoint powers n : seq :=
  match n with O=>one | S j=>mul (block 1) (powers j) end.
Lemma top k : powers k O=1.
Proof. induction k;[easy|]. cbn [powers]. rewrite zero,IHk. easy. Qed.
Lemma combine m n i : powers (m+n) i=mul (powers m) (powers n) i.
Proof.
  revert i. induction m;intro i.
  - cbn [powers Nat.add]. rewrite comm,id1. easy.
  - cbn [Nat.add powers]. rewrite assoc. apply head_eq;[easy|intros;apply IHm].
Qed.
Lemma all_pairs m j : same4 (falling (2*m) (j+j)) (powers j).
Proof.
  induction j;intro i.
  - cbn [Nat.add falling powers]. rewrite Z.sub_diag. apply Z.divide_0_r.
  - replace (S j+S j)%nat with (S (S (j+j))) by lia.
    destruct (adjacent m (j+j) i) as [u U].
    destruct (through _ _ (block 1) IHj i) as [v V]. rewrite (comm (falling _ _) (block 1)),(comm (powers j) (block 1)) in V.
    cbn [powers]. exists (u+v). lia.
Qed.
Theorem normal m : same4 (coeff m) (powers m).
Proof.
  intro i. destruct (lower m i) as [u U],(all_pairs m m i) as [v V].
  replace (m+m)%nat with (2*m)%nat in V by lia. exists (u+v);lia.
Qed.

Theorem even_case m r s : accepts (coeff (m+m)) r s.
Proof.
  apply (proj2 (four_rule _ _ _ _ (first _) (top _) (normal _))).
  exists (scale s (powers m)). split.
  - unfold scale. rewrite top;ring.
  - intros i I. unfold sq. rewrite scaled,comm,scaled,combine;ring.
Qed.
Theorem odd_case m r s :
    accepts (coeff (S (m+m))) r s <-> accepts (block 1) r s.
Proof.
  apply (lift_iff _ _ (powers m));[apply first|easy|apply top|].
  intro i. specialize (normal (S (m+m)) i) as H.
  cbn [powers] in H. rewrite comm. unfold sq.
  assert (E: mul (block 1) (mul (powers m) (powers m)) i=
             mul (block 1) (powers (m+m)) i).
  { apply head_eq;[easy|intros;symmetry;apply combine]. }
  rewrite E. exact H.
Qed.

(* Replacing x with 2x in 1-x^2 makes the square root integral. *)
Lemma doubled m : accepts (block 4) m 1.
Proof.
  apply (proj2 (four_rule (block 4) one m 1 eq_refl eq_refl
     ltac:(intros [|[|[|n]]];unfold block,one;[exists 0|exists 0|exists (-1)|exists 0];ring))).
  exists one. split;[easy|]. intros i _. unfold sq. rewrite id1. ring.
Qed.

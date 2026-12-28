(* Read the translated prefix in a single pass. Scale both coordinates
   by i! at stage i so every operation is integral. Only the low part
   of each coordinate can affect the test on the last output. *)
From Stdlib Require Import Arith ZArith Lia Ring.
Require Import ThreeCorners PolynomialRows SplitRows Segment FourSums.
Open Scope Z_scope.

Definition clip m z := pt (Z.land (x0 z) m) (Z.land (x1 z) m).
Definition mask q := Z.ones (Z.of_nat q).
Lemma shorten q z : near q z (clip (mask q) z).
Proof.
  unfold near;rewrite high_iff. cbn [clip ws wp wn x0 x1]. split;apply erase.
Qed.
Lemma combine q x y z : near q x y -> near q y z -> near q x z.
Proof.
  unfold near. intros A B.
  replace (x-@z) with ((x-@y)+@(y-@z)) by ring;now apply high_add.
Qed.
Lemma unchanged q x : near q x x.
Proof. exists (C 0);ring. Qed.
Lemma sum_near q x y p r :
   near q x y -> near q p r -> near q (x+@p) (y+@r).
Proof.
  unfold near; intros A B.
  replace (x+@p-@(y+@r)) with ((x-@y)+@(p-@r)) by ring;now apply high_add.
Qed.
Lemma mult_near q z x y : near q x y -> near q (z*@x) (z*@y).
Proof.
  unfold near. intro A. replace (z*@x-@z*@y) with (z*@(x-@y)) by ring.
  now apply high_left.
Qed.

Definition w k i := fact i*weight k i.
Lemma closed k i : w k i = phase i*bits i*falling i (Z.of_nat k).
Proof. unfold w,weight. rewrite fall_eq;ring. Qed.
Lemma next k i : w k (S i)=(-2)*(Z.of_nat k-Z.of_nat i)*w k i.
Proof.
  rewrite !closed,twice. unfold phase. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
  cbn [falling];ring.
Qed.

Definition signal k a d i := C (fact i)*@sum k a d i.
Definition carrier k a d i := C (w k i)*@base_part a d i.
Definition charge b i p := C ((-2)*(b-Z.of_nat i))*@p.
Lemma current k a d i :
  charge (Z.of_nat k) i (carrier k a d i)=C (w k (S i))*@base_part a d i.
Proof. rewrite next,ctimes. unfold charge,carrier;ring. Qed.
Lemma carry k a d i :
  carrier k a d (S i)=linear a d (S i)*@charge (Z.of_nat k) i (carrier k a d i).
Proof. rewrite current. unfold carrier. cbn [base_part];ring. Qed.
Lemma read k a d i :
  signal k a d (S i)=C (Z.of_nat (S i))*@(linear a d (S i)*@signal k a d i)
    +@C (bits (d-cost a d (S i)))*@charge (Z.of_nat k) i (carrier k a d i).
Proof. rewrite current. unfold signal,w; cbn [sum fact]. unfold entry. rewrite !ctimes;ring. Qed.

Fixpoint roll m b a d n : E*E :=
  match n with
  | O => (C (bits (d-cost a d O)),linear a d O)
  | S i =>
    let '(v,p):=roll m b a d i in
    let l:=linear a d n in
    let r:=charge b i p in
    (clip m (C (Z.of_nat n)*@(l*@v)+@C (bits (d-cost a d n))*@r),clip m (l*@r))
  end.

Lemma aligned q k a d n :
  let result:=roll (mask q) (Z.of_nat k) a d n in
  near q (signal k a d n) (fst result) /\ near q (carrier k a d n) (snd result).
Proof.
  induction n.
  - split.
    + change (near q (C 1*@sum k a d O) (sum k a d O)).
      rewrite (Rmul_1_l ringE);apply unchanged.
    + unfold carrier,w,weight. rewrite FlatRoster.left.
      change (near q (C 1*@linear a d O) (linear a d O)).
      rewrite (Rmul_1_l ringE);apply unchanged.
  - cbn [roll]. destruct (roll (mask q) (Z.of_nat k) a d n) as [v p].
    cbn [fst snd] in *. destruct IHn as [A B]. rewrite read,carry.
    split; eapply combine;[|apply shorten| |apply shorten].
    + apply sum_near;apply mult_near;apply mult_near;assumption.
    + apply mult_near;apply mult_near;assumption.
Qed.

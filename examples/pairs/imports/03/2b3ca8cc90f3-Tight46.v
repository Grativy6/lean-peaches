From Stdlib Require Import Arith ZArith Lia List.
Require Import AllLifts FineCells Table46 Fork46 ThreeWords Fare46.
Require AllEndings CountGate ClaimOnce RowScale ShortPrice.
Open Scope nat_scope.

Definition need n := Z.to_nat (fee 3805 (CountGate.level n)).
Definition qualifies n := top<=Nat.log2 n /\ Nat.divide (2^need n) (RowScale.ways n 46).
Definition tag n := n mod 512.

(* The thirteen-bit cell is forced by the nine-bit tag. *)
Definition findCell (a:nat) := find (fun p=>Nat.eqb (tag (fst p)) a) cells.
Lemma lookup :
  forallb (fun p=>match findCell (tag (fst p)) with
       | Some q=>Nat.eqb (fst q) (fst p)
       | None=>false end) cells=true.
Proof. vm_compute;reflexivity. Qed.

Lemma decode r v (h:cell r v) :
  exists a,findCell (tag r)=Some a /\ fst a=r.
Proof.
  pose proof (proj1 (forallb_forall _ _) lookup _ h) as t. cbn [fst] in t.
  destruct (findCell (tag r)) as [a|] eqn:e;[|discriminate].
  apply Nat.eqb_eq in t. exists a;auto.
Qed.

Lemma same_cell x y (dx:Nat.divide (2^16) (RowScale.ways x 46))
    (dy:Nat.divide (2^16) (RowScale.ways y 46))
    (eq:tag x=tag y) : x mod 2^13=y mod 2^13.
Proof.
  destruct (deep_cell x dx) as [p a]. destruct (deep_cell y dy) as [q b].
  destruct (decode _ _ a) as [j [u t]]. destruct (decode _ _ b) as [l [w r]].
  assert (trim:forall n,tag (n mod 2^13)=tag n).
  { intro n. unfold tag. change (n mod (512*16) mod 512=n mod 512).
    apply OneSided.small_mod. }
  rewrite !trim in u,w. rewrite eq,w in u. injection u as <-. congruence.
Qed.

Lemma core x y d (deep:16<=d)
    (dx:Nat.divide (2^d) (RowScale.ways x 46))
    (dy:Nat.divide (2^d) (RowScale.ways y 46))
    (same:tag x=tag y) : x mod 2^(d-3)=y mod 2^(d-3).
Proof.
  pose proof (weaker _ _ _ deep dx) as a.
  pose proof (same_cell x y a (weaker _ _ _ deep dy) same) as eq.
  destruct (deep_cell x a) as [v c].
  pose proof (proj1 (proj2 (FineCells.unpack _ _ c))) as high.
  assert (copy:x mod 2^(13+(d-16))=y mod 2^(13+(d-16))).
  { apply (proj1 (translated _ _ c _ _ eq_refl (eq_sym eq) (d-16))).
    transitivity 0.
    - apply divisible. apply (weaker _ d);[lia|exact dx].
    - symmetry. apply divisible. apply (weaker _ d);[lia|exact dy]. }
  now replace (d-3) with (13+(d-16)) by lia.
Qed.

Definition pair d :=
  exists x, x mod 2^13=37 /\ Nat.divide (2^d) (RowScale.ways x 46) /\
    Nat.divide (2^d) (RowScale.ways (x+2^(d-3)) 46) /\
    tag x=tag (x+2^(d-3)) /\
    (x+2^(d-3)) mod 2^(d-3+1) <> x mod 2^(d-3+1).

Theorem sharp d (deep:16<=d) : pair d.
Proof.
  assert (c:cell 37 16) by (unfold cell,cells;do 25 right;left;reflexivity).
  destruct (Read46.reached _ _ c (d-16)) as [y p].
  set (x:=address 37 y).
  change (Nat.divide (2^(16+(d-16))) (RowScale.ways x 46)) in p.
  replace (16+(d-16)) with d in p by lia.
  pose proof (low _ _ c y) as bit. fold x in bit.
  assert (e:(x+2^(d-3)) mod 2^(d-3)=x mod 2^(d-3)).
  { replace (x+2^(d-3)) with (x+1*2^(d-3)) by lia. apply Nat.Div0.mod_add. }
  pose proof (compare_low 13 (d-3) _ _ ltac:(lia) e) as b.
  pose proof (compare_low 9 (d-3) _ _ ltac:(lia) e) as f.
  exists x. split;[assumption|]. split;[assumption|]. split.
  - pose proof (proj2 (translated _ _ c _ _ (eq_trans b bit) bit (d-16))) as w.
    replace (13+(d-16)) with (d-3) in w by lia. replace (16+(d-16)) with d in w by lia.
    apply divisible. rewrite (w e). now apply divisible.
  - split;[symmetry;exact f|apply separates].
Qed.

Lemma top_eq : Z.of_nat top=16982%Z.
Proof. unfold top. rewrite Nat2Z.inj_add,Nat2Z.inj_mul. reflexivity. Qed.

Lemma fee_nat x : Z.of_nat (need x)=fee 3805 (CountGate.level x).
Proof.
  unfold need. rewrite Z2Nat.id;[reflexivity|].
  unfold fee,CountGate.level. apply Z.div_pos;lia.
Qed.

Lemma amount_floor x (l:top<=Nat.log2 x) :
    16<=need x /\ need x<=46*(Nat.log2 x-7).
Proof.
  pose proof (round 3805 (CountGate.level x)).
  rewrite <-fee_nat in H. unfold CountGate.level in H.
  pose proof top_eq. lia.
Qed.

Lemma catches x (h:RowScale.hit x 46) (l:top<=Nat.log2 x) : qualifies x.
Proof.
  split;[assumption|]. apply size;[exact h|pose proof top_eq;lia|exact (proj2 (amount_floor _ l))].
Qed.

Lemma length_mono x y (ord:x<=y) : need x<=need y.
Proof.
  apply Nat2Z.inj_le. rewrite !fee_nat. unfold fee,CountGate.level.
  pose proof (Nat.log2_le_mono _ _ ord). apply Z.div_le_mono;lia.
Qed.

Lemma amount_close x y (a:qualifies x) (b:qualifies y) (lt:x<y)
    (same:tag x=tag y) :
    (2^(fee 3805 (CountGate.level x)-3) | Z.of_nat y-Z.of_nat x)%Z.
Proof.
  pose proof (proj1 (amount_floor _ (proj1 a))) as l.
  pose proof (length_mono x y ltac:(lia)) as inc.
  pose proof (core x y (need x) l (proj2 a) (weaker _ _ _ inc (proj2 b)) same) as e.
  apply eq_sym in e. apply Read46.translation in e.
  unfold PolynomialRows.bits in e.
  rewrite Nat2Z.inj_sub,fee_nat in e by lia. exact e.
Qed.

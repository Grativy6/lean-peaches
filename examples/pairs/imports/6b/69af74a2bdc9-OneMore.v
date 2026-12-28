From Stdlib Require Import List ZArith Lia Bool.
Require Import PolynomialRows SplitRows PanelFacts NearLists SixRows.
Require RowScale ShortPrice.
Open Scope Z_scope.

Lemma before : poly 24 (edge-1)<=bill top.
Proof. apply Z.leb_le;vm_compute;reflexivity. Qed.
Lemma edge_big : 24<edge.
Proof. reflexivity. Qed.
Lemma unit_pos : 0<fact 24.
Proof. reflexivity. Qed.
Lemma od_pos : 0<oddPart.
Proof. reflexivity. Qed.
Lemma raise : (bits 22 | fact 24).
Proof. exists 147926426347074375. reflexivity. Qed.
Lemma top_ok : (bits 4200|top).
Proof. exists 1. vm_compute;reflexivity. Qed.
Local Opaque edge top oddPart poly fact bits.
Definition value (n:nat) := Z.of_nat (RowScale.ways n 24).
Lemma pay n : poly 24 (Z.of_nat n)=bill (value n).
Proof. exact (poly_eq n 24). Qed.
Lemma monotone n m : (n<=m)%nat -> value n <= value m.
Proof. intro H. unfold value. apply Nat2Z.inj_le. now apply ShortPrice.grows. Qed.
Lemma pay_mono x y : 0<=x -> x<=y -> poly 24 x<=poly 24 y.
Proof.
  intros X Y. replace x with (Z.of_nat (Z.to_nat x)) by (rewrite Z2Nat.id by lia;reflexivity).
  replace y with (Z.of_nat (Z.to_nat y)) by (rewrite Z2Nat.id by lia;reflexivity).
  rewrite !pay. unfold bill. apply Z.mul_le_mono_nonneg_l;[pose proof unit_pos;lia|].
  apply monotone. apply Z2Nat.inj_le;lia.
Qed.
Lemma bill_lt x y : bill x<bill y <-> x<y.
Proof. symmetry. exact (Z.mul_lt_mono_pos_l _ _ _ unit_pos). Qed.
Lemma bill_div x y : (bill x|bill y) <-> (x|y).
Proof.
  unfold bill. split;intros [z Z0];exists z.
  - apply (proj1 (Z.mul_cancel_l _ _ (fact 24) ltac:(pose proof unit_pos;lia))).
    rewrite Z0;ring.
  - rewrite Z0;ring.
Qed.
Lemma bill_sub x y : bill x-bill y=bill (x-y).
Proof. unfold bill;ring. Qed.

Definition passes d n :=
   (24<n)%nat /\ top<value n /\ (bits d*oddPart|value n-top).
Definition high h n :=
   (h<=4200)%nat /\ value n<top+bits (4200-h).
Definition ok d h := exists n,passes d n /\ high h n.

Lemma wins d n : (d<=4200)%nat -> passes d n ->
    edge<=Z.of_nat n /\ (bits (d+22) | poly 24 (Z.of_nat n)) /\
    (oddPart | poly 24 (Z.of_nat n) - bill top).
Proof.
  intros L [N [T D]]. split.
  - destruct (Z_le_gt_dec edge (Z.of_nat n));[assumption|].
    pose proof (pay_mono (Z.of_nat n) (edge-1) ltac:(lia) ltac:(lia)) as M.
    rewrite pay in M. apply (proj2 (bill_lt _ _)) in T. pose proof before. lia.
  - rewrite pay,bill_sub. split.
    + assert (E:(bits d|value n)) .
      { replace (value n) with ((value n-top)+top) by ring.
        apply Z.divide_add_r;[eapply Z.divide_trans;[apply Z.divide_mul_l;apply Z.divide_refl|exact D]|].
        apply (lower _ 4200);[lia|exact top_ok]. }
      unfold bill. rewrite concat. destruct E as [u U]. destruct raise as [v V].
      exists (u*v). rewrite V,U. ring.
    + unfold bill. apply Z.divide_mul_r. eapply Z.divide_trans;[|exact D].
      apply Z.divide_mul_r,Z.divide_refl.
Qed.

Lemma up h l : (h<=l)%nat -> bits h<=bits l.
Proof.
  intro H. apply Z.divide_pos_le;[apply positive|now apply raise_bits].
Qed.
Lemma takes_low d n : passes (S d) n -> passes d n.
Proof.
  intros [N [D P]]. split;auto. split;auto. rewrite twice in P.
  eapply Z.divide_trans;[|exact P]. exists 2;ring.
Qed.
Lemma takes_high l h n : (l<=h)%nat -> high h n -> high l n.
Proof.
  intros E [W V]. split;[lia|].
  pose proof (up (4200-h) (4200-l) ltac:(lia)). lia.
Qed.

Definition report d n c := passes d n /\ (forall j,passes d j -> (n<=j)%nat) /\
  (forall h, ok d h <-> (h<=c)%nat).

Lemma attained d n c :
  (91<=d<=96)%nat -> (c<4200)%nat -> compare_row d (Z.of_nat n) c=true ->
  passes d n /\ high c n /\ ~high (S c) n.
Proof.
  intros L C K. unfold compare_row in K.
  apply Bool.andb_true_iff in K as [K J]. apply Bool.andb_true_iff in K as [K I].
  apply Bool.andb_true_iff in K as [K D]. apply Bool.andb_true_iff in K as [W V].
  apply Z.ltb_lt in W. apply Z.ltb_lt in V. apply Z.eqb_eq in D.
  apply Z.ltb_lt in I. apply Z.leb_le in J.
  assert (M:bill (bits d*oddPart)<>0) by
    (unfold bill;pose proof unit_pos;pose proof od_pos;pose proof (positive d);nia).
  rewrite pay,bill_sub,Z.mod_divide,bill_div in D by exact M.
  rewrite pay,bill_lt in V,I. rewrite pay,<-Z.nlt_ge,bill_lt in J.
  split;[unfold passes;split;[lia|auto]|].
  unfold high;split;[split;[lia|assumption]|intros [_ F];contradiction].
Qed.

Lemma read d a c :
  (91<=d<=96)%nat -> (c<4200)%nat -> data d a c=true -> report d (Z.to_nat a) c.
Proof.
  intros D C H. unfold data in H. apply Bool.andb_true_iff in H. destruct H as [Y B].
  assert (A:24<a).
  { unfold compare_row in Y. do 4 apply Bool.andb_true_iff in Y as [Y _].
    now apply Z.ltb_lt. }
  assert (R:Z.of_nat (Z.to_nat a)=a) by (apply Z2Nat.id;lia).
  rewrite <-R in Y.
  destruct (attained _ _ _ D C Y) as [P [V U]].
  assert (minim : forall j, passes d j -> (Z.to_nat a<=j)%nat).
  { intros j E. destruct (wins d j ltac:(lia) E) as [W [X M]].
    apply Nat2Z.inj_le. rewrite R. exact (first_row _ _ _ D B W X M). }
  split;[assumption|]. split;[assumption|].
  intro h. split.
  - intros [j [E G]]. destruct (le_dec h c);[assumption|]. exfalso;apply U.
    destruct (takes_high (S c) h j ltac:(lia) G) as [J K].
    split;[exact J|]. apply Z.le_lt_trans with (value j);auto. now apply monotone,minim.
  - intro L. exists (Z.to_nat a);split;[exact P|]. exact (takes_high _ _ _ L V).
Qed.

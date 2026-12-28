From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Columns Omissions Edges.

Definition thirteen:=13.
Definition fiftyFour:=54.
Definition sixtyTwo:=62.
Definition ninetyTwo:=92.
Definition hundredFourteen:=114.
Definition bill n q := total n q 0 43.

Definition BillLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q =>
   implies (recorded reserve reserve fortyTwo n f)
    (implies (Detect fortyTwo fifteen fifteen n f q)
      (both (leN ninetyTwo (bill n q))
            (implies (leN n seven) (leN hundredFourteen (bill n q))))))))
.

Definition OneReadLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun i =>
   implies (Detect fortyTwo fifteen fifteen n f q)
     (implies (outside i) (implies (leN (cost n q i) one)
        (leN sixtyTwo (total n q fifteen thirteen))))))))
.

Definition TwoReadLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun i =>
   implies (Detect fortyTwo fifteen fifteen n f q)
     (implies (outside i) (implies (leN (cost n q i) two)
        (leN fiftyFour (total n q fifteen thirteen))))))))
.

Definition PortLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q =>
   implies (recorded reserve reserve fortyTwo n f)
     (implies (reliable reserve reserve fortyTwo n fourteen f q)
       (both (leN seven n) (both (leN ninetyTwo (bill n q))
           (implies (leN n seven) (leN hundredFourteen (bill n q)))))))))
.

Lemma live {n i f q} (sep:Detect 42 15 15 n f q) (ex:outside i) : Apart n f q 15 13 i.
Proof.
  intros j l. change (j<13) in l.
  assert(active:Band 42 15 15 (15+j))by(change(15<=15+j /\ 15+j+15<=42);lia).
  split.
  - apply (sep _ _ active (proj1 ex)). change (15+j<>i). unfold outside in ex. lia.
  - intros k u e. change(k<13)in u. change(j<>k)in e.
    apply (sep _ _ active). change(15+k<=42). lia. change(15+j<>15+k). lia.
Qed.
Theorem one_read_law : OneReadLaw.
Proof.
  intros n f q i sep ex cheap.
  assert (h:6*13+16<=total n q 15 13+32) by
    exact (bonus_law n f q 15 13 i 5 1 (live sep ex) cheap ltac:(change(1<=5);lia)).
  change(62<=total n q 15 13). lia.
Qed.
Theorem two_read_law : TwoReadLaw.
Proof.
  intros n f q i sep ex cheap.
  assert(h:6*13+8<=total n q 15 13+32)by
    exact (bonus_law n f q 15 13 i 5 2 (live sep ex) cheap ltac:(change(2<=5);lia)).
  change(54<=total n q 15 13). lia.
Qed.
Lemma floor_cost n q a r k (h:forall i,a<=i->i<a+r->k<=cost n q i) :
    k*r<=total n q a r.
Proof.
  induction r as [|r ih]. rewrite Nat.mul_0_r. apply Nat.le_0_l.
  rewrite Nat.mul_succ_r. cbn [total].
  apply Nat.add_le_mono. apply ih. intros i l u. apply h;lia. apply h;lia.
Qed.
Lemma cut_sum n q a b r : total n q a (b+r)=total n q a b+total n q (a+b) r.
Proof.
  induction r as [|r ih]. rewrite Nat.add_0_r. cbn [total]. lia.
  rewrite Nat.add_succ_r. cbn [total]. rewrite ih, (Nat.add_assoc a b r). lia.
Qed.
Lemma outside_total {n k q} (h:forall i, outside i-> k<=cost n q i) :
    total n q 15 13+30*k<=bill n q.
Proof.
  pose proof (floor_cost n q 0 15 k ltac:(intros;apply h;unfold outside;lia)).
  pose proof (floor_cost n q 28 15 k ltac:(intros;apply h;unfold outside;lia)).
  assert (w : bill n q= total n q 0 15+(total n q 15 13+total n q 28 15)).
  { transitivity (total n q 0 15+total n q 15 (13+15)). exact (cut_sum n q 0 15 (13+15)).
    f_equal. exact (cut_sum n q 15 13 15). }
  lia.
Qed.

Theorem bill_law : BillLaw.
Proof.
  intros n f q actual sep. change(92<=bill n q /\ (n<=7->114<=bill n q)).
  assert (l:5*13<=total n q 15 13+16) by exact
    (charge_law n f q 15 13 0 4 (@live n 0 f q sep ltac:(unfold outside;lia))).
  pose proof (@outside_total n 1 q (fun i e=>outside_law n f q i actual sep e))as base.
  destruct (lt_dec (total n q 15 13)54)as [a|a].
  - assert (z:total n q 15 13+30*3<=bill n q).
    { apply outside_total. intros i e. destruct (le_dec (cost n q i) 2) as [w|w].
      - assert (b:54<=total n q 15 13)by exact (two_read_law n f q i sep e w). lia.
      - lia. }
    lia.
  - destruct (lt_dec (total n q 15 13) 62)as [b|b].
    + assert (z:total n q 15 13+30*2<=bill n q).
      { apply outside_total. intros i e. destruct (le_dec (cost n q i) 1)as [w|w].
        - assert (v:62<=total n q 15 13)by exact (one_read_law n f q i sep e w). lia.
        - lia. }
      lia.
    + split. lia. intro few.
      pose proof (@outside_total n 2 q (fun i e=>second_law n f q i actual sep few e)). lia.
Qed.
Theorem port_law : PortLaw.
Proof.
  intros n f q actual guarantee.
  pose proof (proj1 (miss_law _ _ _ _ _ fixed_law fixed_law 42 n f q actual) guarantee)as d.
  exact (conj (Edges.ceiling_law n f q actual d) (bill_law n f q actual d)).
Qed.

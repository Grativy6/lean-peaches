From Stdlib Require Import List Arith PeanoNat Bool Lia.
Require Import FirstCatch PrimeWalk.
Import ListNotations.
Require Import PrimeClasses.
Require Import ColumnCover PanelMenus.
Require Import GrowingLists Panels820.
Require Import Fork820.

Definition fits (k:nat) (xs:list nat) := NoDup xs /\ B.serves 820 k xs.
Definition payable (b:nat->nat) := exists F:nat->list nat,
  grows F /\ forall k,fits k (F k) /\ length (F k)<=b k.

Definition route (lateFee:bool) k :=
  match k with
  | 3=> if lateFee then choice 3 else early
  | 4=> if lateFee then late else choice 4
  | _=>choice k end.

Lemma repair3 : fits 3 early.
Proof.
  pose proof verified as H.
  exact (arise 3 early (proj2 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) H))))).
Qed.
Lemma repair4 : fits 4 late.
Proof. exact (arise 4 late (proj2 (proj1 (andb_true_iff _ _) verified))). Qed.
Lemma cheapest k : fits k (choice k).
Proof. destruct (exact_at k) as [[nd [S _]] _]. easy. Qed.
Lemma route_cost b k : fits k (route b k) /\
    length (route b k)=price k+(if k=? (if b then 4 else 3) then 1 else 0).
Proof.
  destruct k as [|[|[|[|[|[|k]]]]]];destruct b;
    split;try reflexivity;try exact repair3;try exact repair4;
    first [apply (cheapest 0)|apply (cheapest 1)|apply (cheapest 2)|
        apply (cheapest 3)|apply (cheapest 4)|apply (cheapest 5)|apply (cheapest (6+k))].
Qed.

Lemma stays b : grows (route b).
Proof.
  assert (one:forall k,incl (route b k) (route b (S k))).
  { intros [|[|[|[|[|[|k]]]]]];destruct b;try apply incl_refl;
      intros x H;cbn [route choice early late pool In] in *;
      repeat match goal with h:_ \/ _ |- _=>destruct h as [h|h] end;try contradiction;
      subst x;repeat first [left;reflexivity|right]. }
  intros i j le;induction le as [|j l IH];[apply incl_refl|].
  eapply incl_tran;[exact IH|apply one].
Qed.

Theorem schedule b : payable b <->
  (forall k,price k<=b k) /\ (7<=b 3 \/ 10<=b 4).
Proof.
  split.
  - intros [F [inc h]]. split.
    + intro k;destruct (h k) as [[nd S] le]. destruct (exact_at k) as [[_ [_ best]] e].
      rewrite <-e. exact (Nat.le_trans _ _ _ (best (F k) nd S) le).
    + destruct (h 3) as [[_ A] X]. destruct (h 4) as [[_ D0] Y].
      pose proof (incompatible _ _ A D0 (inc 3 4 ltac:(lia)));lia.
  - intros [lo [x|x]].
    + exists (route false);split;[apply stays|].
      intro k;destruct (route_cost false k) as [ok e];split;[easy|].
      rewrite e;destruct (Nat.eqb_spec k 3) as [->|v];[exact x|].
      rewrite Nat.add_0_r;auto.
    + exists (route true);split;[apply stays|].
      intro k;destruct (route_cost true k) as [ok e];split;[easy|].
      rewrite e;destruct (Nat.eqb_spec k 4) as [->|v];[exact x|].
      rewrite Nat.add_0_r;auto.
Qed.

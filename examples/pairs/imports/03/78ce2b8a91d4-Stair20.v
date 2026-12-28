(* The consecutive question in card #105. The shorter readings use
   independent finite checks on the full initial blocks. *)
From Stdlib Require Import List Bool ZArith Lia PeanoNat Arith.
Require Import PolynomialRows FitWord Cells20 RowCharge Witness20 Panels20.
Import ListNotations.
Open Scope Z_scope.
Lemma test_first : tested first 0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma test_middle : tested middle 1=true.
Proof. vm_compute;reflexivity. Qed.
Lemma test_five : tested five 11=true.
Proof. vm_compute;reflexivity. Qed.
Lemma all_seven d N : (6<=d)%nat -> good d N first.
Proof. intro H. exact (ready _ _ 0 _ test_first H). Qed.
Lemma all_six d N : (7<=d)%nat -> good d N middle.
Proof. intro H. exact (ready _ _ 1 _ test_middle H). Qed.
Lemma all_five d N : (17<=d)%nat -> good d N five.
Proof. intro H. exact (ready _ _ 11 _ test_five H). Qed.
Local Opaque word P pass.
Lemma staircase d L B N : (6<=d)%nat -> (decideZ d L B N <-> (B<=cap d L)%nat).
Proof.
  intro D. unfold cap. destruct (Nat.ltb_spec L 7) as [S|S].
  - split.
    + intro Q. rewrite (at_six d L B N ltac:(lia) Q);easy.
    + intro T. replace B with 0%nat by lia.
      intros x y _ _ _ _ _. apply Z.divide_1_l.
  - split;[exact (fun Q=>at_seven _ _ _ _ S Q)|].
    intros T x y _ _ X Y C.
    assert (A:equal first (word x) (word y)).
    { intros i I. apply in_seq in I;apply (bit_same _ _ _ _ C);lia. }
    pose proof (saves _ _ _ _ _ test_first D X Y A) as E.
    pose proof (locked _ _ _ X Y E) as F.
    pose proof (proj1 (same_side L x y (reduce 1 8 _ _ ltac:(lia) E)) C) as J.
    apply (reduce _ _ _ _ T). destruct (Nat.max_spec (Datatypes.S L) (d-1)) as [[_ ->]|[_ ->]];easy.
Qed.

From Stdlib Require Import List Arith Lia Bool.
Require Import ArrowCode ArrowMenus.
Import ListNotations.
Local Open Scope bool_scope.

Inductive tree : Type := stop | ask (q:nat) (missing found:tree).
Definition yes q := filter (Nat.testbit q).
Definition no q := filter (fun i=>negb (Nat.testbit q i)).

Fixpoint solves palette t (xs:list nat) :=
  match t with
  | stop => (length xs <=? 1)
  | ask q l r =>
    existsb (Nat.eqb q) palette && solves palette l (yes q xs) && solves palette r (no q xs)
  end.
Fixpoint depth t := match t with
  | stop => 0
  | ask _ l r => S (Nat.max (depth l) (depth r)) end.
Fixpoint bill t (xs:list nat) := match t with
  | stop => 0
  | ask q l r => length xs + bill l (yes q xs) + bill r (no q xs) end.

Definition guide :=
  (ask 2405 (ask 2747 (ask 2375 (ask 31 stop stop) stop) (ask 1424 stop (ask 31 stop stop)))
    (ask 1424 (ask 2747 (ask 31 stop stop) stop) (ask 31 (ask 2375 stop stop) (ask 2747 stop stop)))).
Theorem visit : solves masks guide (seq 0 13) = true /\
    solves tests guide (seq 0 13) = true /\
    depth guide=4 /\ bill guide (seq 0 13)=49.
Proof. vm_compute;repeat split;easy. Qed.

Lemma balance q xs : length (yes q xs)+length (no q xs)=length xs.
Proof.
  unfold yes,no. induction xs as [|i xs IH];[easy|].
  cbn [filter];destruct (Nat.testbit q i);cbn [negb length];lia.
Qed.
Theorem capacity p t xs : solves p t xs=true -> length xs<=2^depth t.
Proof.
  revert xs;induction t as [|q l L r R];intros xs s.
  - apply Nat.leb_le;exact s.
  - cbn [solves] in s. rewrite !andb_true_iff in s. destruct s as [[_ U] V].
    specialize (L _ U);specialize (R _ V).
    pose proof (balance q xs).
    pose proof (Nat.pow_le_mono_r 2 _ _ ltac:(lia) (Nat.le_max_l (depth l) (depth r))).
    pose proof (Nat.pow_le_mono_r 2 _ _ ltac:(lia) (Nat.le_max_r (depth l) (depth r))).
    cbn [depth]. rewrite Nat.pow_succ_r';lia.
Qed.
Theorem price p t xs k :
    solves p t xs=true -> (k+1)*length xs<=bill t xs+2^k.
Proof.
  revert xs k;induction t as [|q l L r R];intros xs k s;cbn [bill].
  - cbn [solves] in s;apply Nat.leb_le in s.
    assert (B:k+1<=2^k) by (induction k;[easy|rewrite Nat.pow_succ_r';lia]).
    nia.
  - cbn [solves] in s. rewrite !andb_true_iff in s. destruct s as [[_ U] V].
    destruct k as [|k];[cbn;lia|].
    specialize (L _ k U);specialize (R _ k V).
    pose proof (balance q xs). rewrite Nat.pow_succ_r';nia.
Qed.
Theorem worst t : solves masks t (seq 0 13)=true -> 4<=depth t.
Proof.
  intro H. apply capacity in H. rewrite length_seq in H.
  destruct (le_dec 4 (depth t));[easy|].
  assert (E:depth t <= 3) by lia.
  pose proof (Nat.pow_le_mono_r 2 (depth t) 3 ltac:(lia) E) as Q.
  change (2^depth t <= 8) in Q. lia.
Qed.
Theorem average t : solves masks t (seq 0 13)=true -> 49<=bill t (seq 0 13).
Proof.
  intro H. pose proof (price _ _ _ 4 H) as U. change (65<=bill t (seq 0 13)+16) in U;lia.
Qed.

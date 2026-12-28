(* The opening puzzle. The sharpness witness reads the first tick at the start. *)
From Stdlib Require Import List PeanoNat Arith Lia Bool.
Require Import OneLamp.
Definition g := signal zeroLamp 2 3.
Definition matches a b n :=
  forallb (fun i=>Bool.eqb (g (a+i)) (g (b+i))) (seq 0 n).
Lemma match_prefix a b n : matches a b n=true <-> prefix g n a b.
Proof.
  unfold matches,prefix. rewrite forallb_forall.
  split;intros H i I.
  - apply Bool.eqb_true_iff,H,in_seq;lia.
  - apply in_seq in I. apply Bool.eqb_true_iff,H;lia.
Qed.
Lemma small_check : forallb (fun a=>forallb (fun b=>
   negb (matches a b 10) || Nat.eqb a b) (seq 0 16)) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem shortest t : recovers g 16 t <-> 10<=t.
Proof.
  assert (P:period g 16) by exact (cycle zeroLamp 2 3 ltac:(lia)).
  split.
  - intro H. destruct (le_dec 10 t);[assumption|exfalso].
    assert (T:matches 11 12 9=true) by (vm_compute;reflexivity).
    apply match_prefix in T. assert (E:11 mod 16=12 mod 16).
    { apply H. intros i L. apply T;lia. } discriminate.
  - intros L u v. split;[|intros E i _;exact (forward g 16 P u v E i)].
    intro H. set (a:=u mod 16). set (b:=v mod 16).
    pose proof (forward g 16 P a u (Nat.Div0.mod_mod u 16)) as A.
    pose proof (forward g 16 P b v (Nat.Div0.mod_mod v 16)) as B.
    assert (R:matches a b 10=true).
    { apply match_prefix. intros i I. rewrite A,B. apply H;lia. }
    pose proof small_check as D.
    assert (I:In a (seq 0 16)) by (apply in_seq;unfold a;pose proof (Nat.mod_upper_bound u 16 ltac:(lia));lia).
    assert (J:In b (seq 0 16)) by (apply in_seq;unfold b;pose proof (Nat.mod_upper_bound v 16 ltac:(lia));lia).
    rewrite forallb_forall in D. specialize (D a I). rewrite forallb_forall in D. specialize (D b J).
    rewrite R in D. now apply Nat.eqb_eq.
Qed.

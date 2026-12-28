(* A fixed selection of raw input digits. Positions count from zero. *)
From Stdlib Require Import List Arith PeanoNat Bool Lia ZArith.
Require Import Tape19 River19 Notebook Children ReadPair.
Require Rivals.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque record.

Definition Panel := nat->bool.
Definition slot p i n := (n mod p^(i+1))/p^i.
Definition equal (h:Panel) p l x y :=
  forall i,i<l -> h i=true -> slot p i x=slot p i y.
Definition separates (h:Panel) d := exists i,i<d+2 /\ h i=true /\ slot 19 i (west d)<>slot 19 i (east d).
Definition decides (h:Panel) d :=
  forall x y,valid (S d) x -> valid (S d) y -> equal h 19 (d+3) x y ->
   (extends (S d) x <-> extends (S d) y).
Definition enough (h:Panel) d := h (d+2)=true /\
  (newest d (west (S d))=newest d (east (S d)) \/ separates h d).
Definition works (h:Panel) :=
   forall x y,record 2 x -> record 2 y -> equal h 17 3 x y -> (record 3 x <-> record 3 y).
Definition checks (h:Panel) := h 2=true /\ (h 0=true \/ h 1=true).

Lemma difference h d : ~equal h 19 (d+2) (west d) (east d) -> separates h d.
Proof.
  intro N. set (f:=fun i=>h i && negb (Nat.eqb (slot 19 i (west d)) (slot 19 i (east d)))).
  destruct (existsb f (seq 0 (d+2))) eqn:E.
  - apply existsb_exists in E as [i [I F]]. apply in_seq in I. unfold f in F.
    rewrite andb_true_iff,negb_true_iff,Nat.eqb_neq in F. exists i;split;[lia|exact F].
  - exfalso;apply N. intros j J U. destruct (Nat.eq_dec (slot 19 j (west d)) (slot 19 j (east d)));[easy|].
    assert (T : existsb f (seq 0 (d+2))=true).
    { apply existsb_exists. exists j. split;[apply in_seq;lia|].
      unfold f. rewrite andb_true_iff,negb_true_iff,Nat.eqb_neq;easy. }
    congruence.
Qed.
Lemma preserved d i x a : i<d+2 -> slot 19 i (child d x a)=slot 19 i x.
Proof.
  intro I. unfold slot,child,width. assert (D:Nat.divide (19^(i+1)) (19^(d+2))).
  { exists (19^(d+2-(i+1))). rewrite <-Nat.pow_add_r. f_equal;lia. }
  destruct D as [m M]. rewrite M,Nat.mul_assoc,Nat.Div0.mod_add;easy.
Qed.
Lemma watches h d x y i j : x<width d -> y<width d -> i<19 -> j<19 ->
  (equal h 19 (d+3) (child d x i) (child d y j) <->
   equal h 19 (d+2) x y /\ (h (d+2)=true -> i=j)).
Proof.
  intros X Y I J.
  assert (L :forall a b,a<width d -> b<19 -> slot 19 (d+2) (child d a b)=b).
  { intros a b A B. destruct (join _ _ _ A B) as [K [_ R]].
    unfold slot. replace (d+2+1) with (S d+2) by lia.
    rewrite Nat.mod_small by exact K;exact R. }
  split.
  - intro G. split.
    + intros z Z U. specialize (G z ltac:(lia) U). now rewrite !preserved in G by easy.
    + intro H. specialize (G (d+2) ltac:(lia) H). now rewrite (L _ _ X I),(L _ _ Y J) in G.
  - intros [A B] t T H. destruct (Nat.eq_dec t (d+2)) as [-> |N].
    + rewrite (L _ _ X I),(L _ _ Y J). auto.
    + rewrite !preserved by lia. apply A;easy || lia.
Qed.

Lemma line h d : decides h d -> enough h d.
Proof.
  intro P.
  assert (H : forall x y i j,several d x -> several d y -> i<19 -> j<19 ->
         equal h 19 (d+2) x y -> (h (d+2)=true -> i=j) ->
         (extends (S d) (child d x i) <-> extends (S d) (child d y j))).
  { intros x y i j X Y I J A B. apply P.
    - apply choices. exists x,i;easy.
    - apply choices. exists y,j;easy.
    - apply (watches _ _ _ _ _ _ (proj1 (inside _ _ X)) (proj1 (inside _ _ Y)) I J);easy. }
  set (a:=newest d (west (S d))).
  set (b:=newest d (east (S d))).
  assert (I : a<19) by exact (proj1 (chosen 214%Z d (or_introl eq_refl))).
  split.
  - destruct (h (d+2)) eqn:E;[easy|].
    set (j:=if a=?0 then 1 else 0).
    assert (Z:j<19 /\ j<>a) by (unfold j;destruct (Nat.eqb_spec a 0);lia).
    specialize (H (west d) (west d) a j (or_introl eq_refl) (or_introl eq_refl)
       I ltac:(lia) ltac:(intros k K U;easy) ltac:(discriminate)).
    rewrite !west_correct in H by lia. exfalso. apply (proj2 Z),H;easy.
  - destruct (Nat.eq_dec a b) as [A|N];[left;easy|right].
    apply difference. intro D.
    specialize (H (west d) (east d) a a (or_introl eq_refl) (or_intror eq_refl)
       I I D ltac:(easy)).
    rewrite west_correct,east_correct in H by easy. apply N,H;easy.
Qed.
Theorem panel h d : decides h d <-> enough h d.
Proof.
  split;[apply line|]. intros [H C] x y X Y R.
  apply choices in X as [u [i [U [I X]]]].
  apply choices in Y as [v [j [V [J Y]]]].
  subst x y.
  apply (watches _ _ _ _ _ _ (proj1 (inside _ _ U)) (proj1 (inside _ _ V)) I J) in R.
  destruct R as [B E]. specialize (E H);subst j.
  assert (G : newest d (west (S d))=newest d (east (S d)) \/ u=v).
  { destruct C as [M|[k [K [A N]]]];[auto|].
    specialize (B k K A). destruct U as [-> | ->], V as [-> | ->];intuition congruence. }
  destruct G as [D| ->];[|easy].
  destruct U as [-> | ->], V as [-> | ->];try easy.
  - rewrite west_correct,east_correct,D by easy;easy.
  - rewrite west_correct,east_correct,D by easy;easy.
Qed.

Lemma latest n : slot 17 2 n=Rivals.child n.
Proof.
  change ((n mod 4913)/289=Rivals.child n).
  rewrite Rivals.pack,Nat.mul_comm,Nat.div_add,Nat.div_small;try lia.
  apply Nat.mod_upper_bound;lia.
Qed.
Lemma middle n : record 2 n -> (slot 17 1 n=2 <-> Rivals.nine n).
Proof.
  intro R. unfold Rivals.nine,digit. rewrite Rivals.reduce.
  change ((n mod 289)/17=2 <-> (n mod 289) mod 17=9).
  destruct (proj1 (stage2 n) R) as [-> | ->];vm_compute;intuition discriminate.
Qed.
Theorem panel17 h : works h <-> checks h.
Proof.
  split.
  - intro G. destruct Rivals.witnesses as [X [Y [A _]]].
    assert (Z:record 2 332) by exact (proj2 (stage2 332) (or_intror eq_refl)).
    assert (U:~record 3 332) by (intro E;pose proof (proj1 (stage3 _) E);discriminate).
    assert (V:~record 3 52) by (intro E;pose proof (proj1 (stage3 _) E);discriminate).
    split.
    + destruct (h 2) eqn:E;[easy|]. exfalso. apply U.
      refine (proj1 (G _ _ Y Z _) A).
      intros [|[|[|i]]] I H;[easy|easy|congruence|lia].
    + destruct (h 0) eqn:E,(h 1) eqn:F;[left;easy|left;easy|right;easy|].
      exfalso. apply V. refine (proj1 (G _ _ Y X _) A).
      intros [|[|[|i]]] I H;[congruence|congruence|easy|lia].
  - intros [C B] x y X Y H. rewrite (Rivals.test_exact _ X),(Rivals.test_exact _ Y).
    pose proof (H 2 ltac:(lia) C) as W. rewrite !latest in W. rewrite W.
    destruct B as [M|M].
    + pose proof (H 0 ltac:(lia) M) as K.
      unfold Rivals.nine,digit. change ((x mod 17)/1=(y mod 17)/1) in K.
      rewrite !Nat.div_1_r in K. rewrite K;easy.
    + rewrite <-(middle x X),<-(middle y Y),(H 1 ltac:(lia) M);easy.
Qed.

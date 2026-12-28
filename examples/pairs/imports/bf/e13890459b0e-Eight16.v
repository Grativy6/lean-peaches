From Stdlib Require Import List Arith Lia Permutation.
Require Import Covers16 Pieces16 Good16 Once16 Rates16 AtMost16.
Import ListNotations.
Open Scope bool_scope.

Definition grid : list nat := [80;10;7;83;84;85;86;87;88;89;90;91;92;93;94;25;53;24;98;99;100;101;102;103;104;105;106;107;108;109;110;21;15;16;26;6;116;117;118;119;120;121;122;123;124;125;126;127;23;62;22;131;132;133;134;135;136;137;138;139;140;141;142;143;12;145].
Definition rate x := nth x grid 1.
Definition eightW : list (list nat) :=
  [relay;mirror;pieces 4 0 0 [];pieces 2 0 0 [2];pieces 2 0 0 [35];
   pieces 0 0 0 [2;2];pieces 0 0 0 [2;35];pieces 0 0 0 [35;35]].

Definition checkRate p :=
   forallb (fun i=>(0<?p i) &&
     forallb (fun j=>negb (p i=?p j) || (i=?j)) (seq 0 66)) (seq 0 66).

Lemma rate_sound p : checkRate p=true -> distinct p.
Proof.
  intro h.
  assert (c:forall i,i<=65 -> 0<p i /\
     forallb (fun j=>negb (p i=?p j) || (i=?j)) (seq 0 66)=true).
  { intros i e. pose proof (proj1 (forallb_forall _ _) h i (proj2 (in_seq 66 0 i) ltac:(lia))) as t.
    rewrite Bool.andb_true_iff,Nat.ltb_lt in t. exact t. }
  split;[intros i m;exact (proj1 (c i m))|].
  intros i j u v m. pose proof (proj1 (forallb_forall _ _) (proj2 (c i u)) j
     (proj2 (in_seq 66 0 j) ltac:(lia))) as t.
  cbn beta in t. rewrite m,Nat.eqb_refl in t. cbn [negb orb] in t. now apply Nat.eqb_eq.
Qed.
Theorem injective : distinct rate.
Proof. apply rate_sound. vm_compute;reflexivity. Qed.

Definition enough p v := forallb (fun xs => v<=?bill p xs) pure.
Lemma enough_sound p v : enough p v=true -> lowerBound p v.
Proof.
  intro h. apply price. intros xs m. apply Nat.leb_le.
  exact (proj1 (forallb_forall _ _) h xs m).
Qed.
Theorem no_less : lowerBound rate 548.
Proof. apply enough_sound. vm_compute;reflexivity. Qed.

Definition offered (P:list nat->Prop) n :=
  exists rs, length rs=n /\ apart rs /\ forall xs,In xs rs -> P xs.

Lemma here : forall xs,In xs eightW -> small xs.
Proof.
  assert (r:small relay) by (apply listed_ok;right;left;apply Permutation_refl).
  assert (s:small mirror) by (apply listed_ok;right;right;apply Permutation_refl).
  assert (x:In 2 outposts) by (apply outpost;reflexivity).
  assert (y:In 35 outposts) by (apply outpost;reflexivity).
  intros xs [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]];
     try assumption;apply basic;split;try reflexivity.
  all:unfold usable;intros i m;cbn [In] in m;intuition congruence.
Qed.

Theorem reached : offered (winner rate 548) 8.
Proof.
  assert (u:forallb (fun xs=>bill rate xs=?548) eightW=true) by (vm_compute;reflexivity).
  exists eightW. split;[reflexivity|]. split;[apply once;vm_compute;reflexivity|].
  intros xs m. split;[now apply here|]. split;[|exact no_less].
  apply Nat.eqb_eq. exact (proj1 (forallb_forall _ _) u xs m).
Qed.

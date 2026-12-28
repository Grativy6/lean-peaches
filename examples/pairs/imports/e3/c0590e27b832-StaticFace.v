(* A view from the five-vertex core of the first family. The attachment
   has a singleton at every next level up to the fork. *)
From Stdlib Require Import Arith List Bool Lia.
Require Import Neighbour SevenRoles Places TwoPatterns Realize.
Import ListNotations.

Definition core (i:role) :=match i with End1|End2=>false|_=>true end.
Definition hop o i := if eqRole i o then 0 else if fixed A false o i then 1 else 2.
Definition level k o (x:labelset k) :=
  match x with
  | inl r=>if core r then hop o r else hop o Join+2+k
  | inr i=>hop o Join+1+num i
  end.
Lemma bounded o r : hop o r<=2.
Proof. unfold hop;destruct (eqRole r o);[lia|destruct (fixed _ _ _ _);lia]. Qed.
Lemma start k o : core o=true -> level k o (room k o)=0.
Proof. intro C;change ((if core o then hop o o else hop o Join+2+k)=0).
  rewrite C;unfold hop;destruct (eqRole o o);congruence.
Qed.
Lemma along k o b i j : core o=true -> fixed A b i j=true ->
    level k o (room k j)<=S (level k o (room k i)).
Proof.
  destruct o,i,j;cbn [core fixed];intros;try discriminate;cbn [room level core hop eqRole fixed];
  try apply Nat.le_succ_diag_r;now destruct b;vm_compute;lia.
Qed.
Lemma port_level k o b i (v:ix (S k)) : attached A b i v=true ->
   level k o (lane v)<=S (level k o (room k i)) /\
   level k o (room k i)<=S (level k o (lane v)).
Proof.
  rewrite attach_iff. intros [[-> P]|[H P]].
  - cbn [entry level lane room core];lia.
  - cbn [exits In] in H. destruct H as [<-|[<-|[]]];cbn [level lane room core];lia.
Qed.
Lemma walk_level k o b : core o=true -> forall x y,net k A b x y=true ->
    level k o y <= S (level k o x).
Proof.
  intros C [i|u] [j|v].
  - apply along,C.
  - intro T;apply (port_level _ _ _ _ _ T).
  - intro T;apply (port_level _ _ _ _ _ T).
  - cbn [net level]. unfold consecutive;rewrite orb_true_iff,!Nat.eqb_eq;lia.
Qed.
Lemma core_step b o i : core o=true -> core i=true -> i<>o ->
    exists j,core j=true /\ fixed A b j i=true /\ hop o j<hop o i.
Proof.
  assert (table:forallb (fun u=>forallb (fun v=>
    if (core u && core v) then if eqRole v u then true else
    existsb (fun w=>core w && fixed A b w v && (hop u w <? hop u v)) positions
    else true) positions) positions=true) by (destruct b;vm_compute;easy).
  intros O I N;rewrite forallb_forall in table.
  specialize (table o (every Seven o)). rewrite forallb_forall in table.
  specialize (table i (every Seven i)). rewrite O,I in table.
  destruct (eqRole i o);[contradiction|].
  apply existsb_exists in table as [j [_ J]].
  rewrite !andb_true_iff,Nat.ltb_lt in J;exists j;tauto.
Qed.

Lemma path_before k (i:ix (S k)) : num i<>0 ->
   exists j:ix (S k), S (num j)=num i.
Proof.
  intro N;pose proof (inside i). exists (pick k (num i-1));rewrite chosen by lia;lia.
Qed.
Lemma path_after k (i:ix (S k)) : num i<>k ->
   exists j:ix (S k), S (num i)=num j.
Proof.
  intro N;pose proof (inside i). exists (pick k (S (num i)));rewrite chosen by lia;reflexivity.
Qed.
Lemma toward k o b i : core o=true -> room k i<>room k o ->
  exists y,net k A b y (room k i)=true /\ level k o y<level k o (room k i).
Proof.
  intros C N. destruct (core i) eqn:U.
  - destruct (core_step b o i C U ltac:(intro;subst;contradiction)) as [j [G [E L]]].
    exists (room k j). split;[exact E|]. cbn [level room];now rewrite G,U.
  - exists (lane (top k)). split.
    + apply attach_iff;right. split;[destruct i;cbn in *;intuition discriminate|reflexivity].
    + cbn [level lane room];rewrite U;change (hop o Join+1+k<hop o Join+2+k);lia.
Qed.
Theorem from_core k o b : core o=true ->
    sight (house k) (net k A b) (room k o) (level k o).
Proof.
  intro C;split;[apply start,C|]. split;[apply walk_level,C|].
  intros [i|u] N;[apply toward;assumption|].
  destruct (Nat.eq_dec (num u) 0) as [H|H].
  - exists (room k Join). split;[apply attach_iff;left;easy|cbn [level room core];lia].
  - destruct (path_before k u H) as [v V0]. exists (lane v);split.
    + apply orb_true_iff;left;now apply Nat.eqb_eq.
    + cbn [level lane];lia.
Qed.

Lemma tip_switch k x y : level k Eye x<=2 -> net k A false x y=net k A true x y.
Proof.
  destruct x as [i|u],y as [j|v];cbn [level net].
  - destruct i,j;try reflexivity;cbn [core];change (hop Eye Join) with 2;lia.
  - intro;reflexivity.
  - intro;reflexivity.
  - intro;reflexivity.
Qed.

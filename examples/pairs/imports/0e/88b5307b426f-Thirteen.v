(* Finite one-out-of-each-list constraints. The labels are the initial
   residues of the #118 tests. A label can be retained or left out. *)
From Stdlib Require Import List Bool Arith Lia.
Require Import ReadingPlan.
Import ListNotations.
Open Scope nat_scope.

Definition rules := [[78];[571];[974];[1102];[1467];[1998];[2126];[4046];[4174];[187;206];[315;334];[443;462];[1595;1614]].
Definition demands := map names (seq 0 47).
Definition meets (xs ys:list nat) := exists x,In x xs /\ In x ys.
Definition serves xs (rs:list (list nat)) := forall r, In r rs -> meets r xs.
Definition forces (xs ys:list nat) := forallb (fun x=>existsb (Nat.eqb x) ys) xs.
Definition enough rs us := forallb (fun u=>existsb (fun r=>forces r u) rs) us.

Lemma on_list x xs : existsb (Nat.eqb x) xs=true <-> In x xs.
Proof.
  rewrite existsb_exists. split.
  - intros [y [Y B]];apply Nat.eqb_eq in B;now subst y.
  - intro X;exists x;split;[assumption|apply Nat.eqb_refl].
Qed.
Lemma shorter xs rs us : enough rs us=true -> serves xs rs -> serves xs us.
Proof.
  unfold enough. rewrite forallb_forall. intros F G u U.
  specialize (F _ U);apply existsb_exists in F as [r [R E]].
  unfold forces in E;rewrite forallb_forall in E.
  destruct (G r R) as [x [Y A]]. exists x;rewrite <-on_list;auto.
Qed.
Lemma reduced : enough demands rules=true /\ enough rules demands=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition covers xs := forall i,i<47 -> meets (names i) xs.
Lemma equivalent xs : covers xs <-> serves xs rules.
Proof.
  assert (D:covers xs <-> serves xs demands).
  { unfold covers,serves,demands;split.
    - intros C r R;apply in_map_iff in R as [i [<- I]];apply in_seq in I;apply C;lia.
    - intros H i I;apply H,in_map,in_seq;lia. }
  rewrite D. split;apply shorter;apply reduced.
Qed.

Fixpoint apart (rs:list (list nat)) :=
 match rs with
 | []=>true
 | x::xs=>forallb (fun y=>negb (existsb (Nat.eqb y) (concat xs))) x && apart xs
 end.
Lemma clean : apart rules=true.
Proof. vm_compute;reflexivity. Qed.

Lemma pick_one xs rs : apart rs=true -> serves xs rs ->
   exists ys:list nat, NoDup ys /\ incl ys xs /\ incl ys (concat rs) /\ length ys=length rs.
Proof.
  induction rs as [|r rs I];intros A F.
  - exists [];repeat split;try constructor;intros a H;destruct H.
  - cbn [apart] in A. rewrite andb_true_iff,forallb_forall in A.
    destruct A as [D T]. destruct (F r (or_introl eq_refl)) as [x [X B]].
    destruct (I T ltac:(intros s S0;apply F;now right)) as [ys [U [L [M N]]]].
    exists (x::ys);split.
    + constructor;[|assumption]. intro J.
      specialize (D x X);apply negb_true_iff in D.
      pose proof (proj2 (on_list _ _) (M x J));congruence.
    + split;[intros z [<-|R];auto|]. split.
      * intros z [<-|R];cbn [concat];apply in_or_app;auto.
      * cbn;now rewrite N.
Qed.

Lemma minimum xs : covers xs -> 13<=length xs.
Proof.
  intro T;apply equivalent in T. destruct (pick_one _ _ clean T) as [ys [U [L [_ N]]]].
  change (length rules<=length xs);rewrite <-N. exact (NoDup_incl_length U L).
Qed.
Definition plan := [78;571;974;1102;1467;1998;2126;4046;4174;187;315;443;1595].
Lemma achieves : covers plan.
Proof.
  apply equivalent. assert (C:forallb (fun r=>existsb (fun b=>existsb (Nat.eqb b) plan) r) rules=true).
  { vm_compute;reflexivity. }
  rewrite forallb_forall in C. intros r R;specialize (C r R);rewrite existsb_exists in C.
  destruct C as [x [X B]]. exists x;split;[assumption|now apply on_list].
Qed.

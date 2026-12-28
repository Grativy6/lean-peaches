(* Fullness is phrased through ordinary endings. A shortage rules out
   this exact census in any width at which a full roster is requested. *)
From Stdlib Require Import ZArith List Lia Arith.
Require Import EarlyCounts AllIntervals WholeCount ReadingPlan FourSites.
Open Scope nat_scope.

Definition projected k d :=
  exists b, forall q,b<=q -> exists rs:list nat,
    NoDup rs /\ (forall y,reaches k q y <-> In y rs) /\ length rs+d=k.
Lemma arrive k q (d:Z) : (0<=d<=Z.of_nat k)%Z ->
   precise k q (Z.of_nat k-d)%Z ->
   exists rs:list nat, NoDup rs /\ (forall y,reaches k q y <-> In y rs) /\
   length rs+Z.to_nat d=k.
Proof.
  intros D [rs [U [P E]]]. exists rs;split;[assumption|]. split;[assumption|lia].
Qed.
Definition delta k := Z.to_nat (losses k).
Definition rows := filter (fun k=>Nat.eqb (delta k) 2) (seq 0 2049).

Lemma delta_range k : delta k=0 \/ delta k=2.
Proof. unfold delta,losses;destruct (andb _ _);[right|left];reflexivity. Qed.
Lemma delta_labels k : k<=2048 -> (In k rows <-> delta k=2).
Proof.
  intro L;unfold rows. rewrite filter_In,in_seq,Nat.eqb_eq;lia.
Qed.
Lemma census : length rows=127 /\ NoDup rows.
Proof. split;[vm_compute;reflexivity|apply NoDup_filter,seq_NoDup]. Qed.
Theorem count_early k : k<=2048 -> projected k (delta k).
Proof.
  intros L. exists 55;intros q Q. apply arrive.
  - destruct (Nat.lt_ge_cases k 2) as [B|B].
    + destruct k as [|[|k]];[vm_compute;split;discriminate|vm_compute;split;discriminate|lia].
    + unfold losses;destruct (andb _ _);lia.
  - apply first_range;lia.
Qed.

Definition block s := forall j,j<44 -> projected (s+j) 0.
Theorem filled : block (Z.to_nat 6063).
Proof.
  intros j J.
  set (k:=Z.to_nat 6063+j).
  assert (D:(6063<=Z.of_nat k<6107)%Z).
  { unfold k;rewrite Nat2Z.inj_add,Z2Nat.id by lia;lia. }
  assert (L:losses k=0%Z).
  { unfold losses;replace (Z.leb (Z.of_nat k) 2048) with false by (symmetry;apply Z.leb_gt;lia).
    reflexivity. }
  change (projected k (Z.to_nat 0)). rewrite <-L.
  exists 55;intros q Q. apply arrive;[rewrite L;lia|apply wide_range;lia].
Qed.
Theorem least s : block s -> Z.to_nat 6063<=s.
Proof.
  intro A. destruct (Z.lt_ge_cases (Z.of_nat s) 6063) as [H|H];[|lia].
  destruct (no_earlier s H) as [i [B X]].
  destruct (A i B) as [d R].
  destruct (R d (le_n d)) as [xs [U [P E]]].
  specialize (X d xs U (fun r Y=>proj2 (P r) Y));lia.
Qed.

From Stdlib Require Import List NArith Bool PeanoNat Lia.
Import ListNotations.
Open Scope N_scope.


Definition winners : list N := [
  1547; 659; 1171; 1299; 1555; 1187; 1315; 1571; 707;
  1219; 1347; 1603; 1667; 653; 1165; 1293; 1549; 1109;
  405; 661; 1173; 789; 1301; 1557; 677; 1189; 1317;
  1573; 709; 1221; 1349; 1605; 1669; 1561; 1577; 1225;
  1353; 1609; 1617; 662; 1174; 1302; 1558; 1190; 1318;
  1574; 710; 1222; 1350; 1606; 1226; 1610].

Definition maximal : list N := [
  903; 1415; 1799; 1419; 1929; 1087; 1135; 1147; 939;
  1465; 1521; 1969; 2017; 1150; 942; 1934; 1402; 255;
  383; 639; 495; 879; 507; 891; 1017; 510; 894;
  1018; 1978; 2034; 2044].

Definition privateRows : list N := [
  647; 1159; 1543; 1163; 1673; 1047; 1095; 1107; 651;
  1177; 1233; 1585; 1633; 1110; 678; 1166; 1354; 151;
  279; 535; 397; 781; 403; 787; 665; 406; 790;
  714; 1178; 1234; 668].

Definition subset (s m:N) := N.eqb (N.land s m) s.
Definition weight (m:N) : nat :=
  ((if subset 1%N m then 1 else 0) +
   (if subset 2%N m then 1 else 0) +
   (if subset 4%N m then 1 else 0) +
   (if subset 8%N m then 1 else 0) +
   (if subset 16%N m then 1 else 0) +
   (if subset 32%N m then 1 else 0) +
   (if subset 64%N m then 1 else 0) +
   (if subset 128%N m then 1 else 0) +
   (if subset 256%N m then 1 else 0) +
   (if subset 512%N m then 1 else 0) +
   (if subset 1024%N m then 1 else 0))%nat.
Definition containsWinner (m:N) := existsb (fun s=>subset s m) winners.
Definition covered (m:N) := existsb (fun s=>subset m s) maximal.
Definition five (m:N) := Nat.eqb (weight m) 5.
Definition grid := map N.of_nat (seq 0 2048).
Definition designs := filter five grid.
Definition valid (m:N) :=
  (containsWinner m || covered m) && negb (containsWinner m && covered m) &&
   (negb (five m) || Bool.eqb (containsWinner m) (existsb (N.eqb m) winners)).

Theorem lattice_law : forallb valid grid=true.
Proof. vm_compute. reflexivity. Qed.

Theorem totals_law : length designs=462%nat /\ length (filter containsWinner designs)=52%nat /\
    length (filter covered designs)=410%nat.
Proof. vm_compute. repeat split;reflexivity. Qed.

Theorem trans_law (a b c:N) (h:subset a b=true) (g:subset b c=true) : subset a c=true.
Proof.
  unfold subset in *. apply N.eqb_eq in h,g. apply N.eqb_eq.
  rewrite <-h at 1. rewrite <-N.land_assoc,g,h. reflexivity.
Qed.

Theorem bit_law (a b i:N) (s:subset a b=true) (h:N.testbit a i=true) : N.testbit b i=true.
Proof.
  unfold subset in s. apply N.eqb_eq in s.
  apply (f_equal (fun t=>N.testbit t i)) in s. cbv beta in s.
  rewrite N.land_spec,h in s. exact s.
Qed.

Theorem distinct_law : NoDup designs.
Proof.
  unfold designs,grid. apply NoDup_filter.
  assert (aux:forall xs,NoDup xs -> NoDup (map N.of_nat xs)).
  { intros xs h. induction h as [|x xs hx ok ih].
    - constructor.
    - cbn [map]. constructor. intros g. apply in_map_iff in g. destruct g as [y [e z]].
      apply Nat2N.inj in e. subst y. contradiction. exact ih. }
  apply aux,seq_NoDup.
Qed.

Theorem grid_law (m:N) : In m grid <-> m<2048.
Proof.
  unfold grid. rewrite in_map_iff. split.
  - intros [x [e i]]. apply in_seq in i. subst m. lia.
  - intro h. exists (N.to_nat m). split. apply N2Nat.id. apply in_seq. lia.
Qed.

Theorem sample_law (m:N) : In m designs <-> m<2048 /\ weight m=5%nat.
Proof.
  unfold designs,five. rewrite filter_In,grid_law,Nat.eqb_eq. tauto.
Qed.

Theorem tested_law (m:N) (h:m<2048) : valid m=true.
Proof. exact (proj1 (forallb_forall _ _) lattice_law m (proj2 (grid_law m) h)). Qed.

Theorem fifth_law (m:N) (h:m<2048) (k:weight m=5%nat) :
    containsWinner m=true <-> In m winners.
Proof.
  pose proof (tested_law m h) as g. unfold valid in g.
  apply andb_true_iff in g. destruct g as [_ r].
  assert (t:five m=true) by (unfold five;apply Nat.eqb_eq;assumption).
  rewrite t in r. cbn [negb orb] in r. apply Bool.eqb_prop in r. rewrite r,existsb_exists.
  split.
  - intros [x [u v]]. apply N.eqb_eq in v. subst x. exact u.
  - intros z. exists m. split. assumption. apply N.eqb_refl.
Qed.

Theorem partition_law (m:N) (h:m<2048) : containsWinner m=true \/ covered m=true.
Proof.
  pose proof (tested_law m h) as g. unfold valid in g. apply andb_true_iff in g.
  destruct g as [u _]. apply andb_true_iff in u. apply orb_true_iff, (proj1 u).
Qed.

Theorem frequencies_law :
    length (filter (subset 16) winners)=17%nat /\ length (filter (subset 1024) winners)=42%nat.
Proof. vm_compute. split;reflexivity. Qed.

Fixpoint unique (xs:list N) : bool :=
  match xs with
  | [] => true
  | a::rest => negb (existsb (N.eqb a) rest) && unique rest
  end.

Theorem unique_law (xs:list N) : unique xs=true -> NoDup xs.
Proof.
  induction xs as [|a xs ih]. intros. constructor.
  cbn [unique]. intros h. apply andb_true_iff in h. destruct h as [x y]. constructor.
  - intros k. assert (t:existsb (N.eqb a) xs=true).
    { apply existsb_exists. exists a. split. assumption. apply N.eqb_refl. }
    rewrite t in x. discriminate.
  - apply ih,y.
Qed.

Theorem table_law : length winners=52%nat /\ NoDup winners /\
    forallb (fun m=> (m <? 2048) && five m) winners=true /\
    length maximal=31%nat /\ NoDup maximal /\ length privateRows=31%nat /\ NoDup privateRows.
Proof. repeat apply conj;try apply unique_law;vm_compute;reflexivity. Qed.

Theorem separation_law :
    forallb (fun m=> ((m <? 2048) && five m && covered m) &&
      forallb (fun t=> (m =? t) || containsWinner (N.lor m t)) privateRows) privateRows=true.
Proof. vm_compute. reflexivity. Qed.

From Stdlib Require Import List ZArith Arith Bool Lia.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram AllExponents.
Import ListNotations.
Require Import CutoffSteps JoinPrefix EighteenRows SortedGap.
Local Open Scope nat_scope.
Require Import OddPositions PolynomialRows SplitRows.
Local Open Scope Z_scope.
Require Import Ends16 CrossLists.
Require Import RecordTest OptimalRow DigitRecords.
Local Open Scope nat_scope.

Definition interval (d:nat) t := (fromD t<=?d) && (d<=?toD t).
Definition pick d := match find (interval d) catalogue with
  | Some m=>m |None=>ticket 0 0 0 0 0 0 0 end.
Definition atRow d := Z.to_nat (row (pick d)).
Definition best d := high (pick d).
Lemma ranges : forallb (fun i=>match find (interval i) catalogue with
    | Some _ => true | None=>false end) (seq 0 185) = true.
Proof. vm_compute;reflexivity. Qed.
Lemma found d (h:d<=184) : In (pick d) catalogue /\ fromD (pick d)<=d<=toD (pick d).
Proof.
  pose proof (proj1 (forallb_forall _ _) ranges d ltac:(apply in_seq;lia)) as K.
  cbv beta in K;unfold pick.
  destruct (find (interval d) catalogue) eqn:E;[|discriminate].
  pose proof (find_some _ _ E) as V.
  unfold interval in V;rewrite andb_true_iff,!Nat.leb_le in V;exact V.
Qed.
Local Opaque check catalogue goal value countAt atRow.
Theorem quote_row d (h:d<=184) : reads (atRow d) (best d) d /\
    (forall n,low n d -> atRow d<=n) /\ forall a, possible a d <-> a<=best d.
Proof.
  destruct (found _ h) as [z [a b]].
  pose proof (proj1 (forallb_forall _ _) checked _ z) as T.
  destruct (exact_test _ T _ a b) as [A [M C]].
  split;[exact A|split;[|exact C]].
  intros n l. specialize (M n l). change (Z.to_nat (row (pick d))<=n). lia.
Qed.

Lemma restrict n h d a b (x:reads n h d) (u:a<=h) (v:b<=d) : reads n a b.
Proof.
  destruct x as [[f [gt z]] [cap H]]. split.
  - exact (conj f (conj gt (desc _ _ _ v z))).
  - split;[lia|exact (Z.lt_le_trans _ _ _ H (smaller _ _ u))].
Qed.

Definition allSplits w := forall h d,h+d<=w -> possible h d.
Lemma budget : forallb (fun i=>184<=?best i+i) (seq 0 185)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fails : best 21=163.
Proof. vm_compute;reflexivity. Qed.
Theorem sharp w : allSplits w <-> w<=184.
Proof.
  split.
  - intro H. destruct (le_dec w 184);[easy|].
    pose proof (proj1 (proj2 (proj2 (quote_row 21 ltac:(lia))) 164) (H 164 21 ltac:(lia))) as V.
    rewrite fails in V;lia.
  - intros cap h d hi. apply (proj2 (proj2 (proj2 (quote_row d ltac:(lia))) h)).
    pose proof (proj1 (forallb_forall _ _) budget d ltac:(apply in_seq;lia)) as T.
    cbv beta in T;apply Nat.leb_le in T;lia.
Qed.

Definition anchors := [0;20;41;66;91;113;133;154].
Definition samples := [19;40;65;90;112;132;153;166].
Definition serves xs := forall d,d<=166 -> exists n,In n xs /\ reads n (166-d) d.

Lemma sufficient : forallb (fun i=>existsb (fun j=>(i<=?j) && (166-i<=?best j)) samples)
    (seq 0 167)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wide : forallb (fun i=>forallb (fun j=>negb (i<?j) || (best j<?166-i)) anchors) anchors=true.
Proof. vm_compute;reflexivity. Qed.
Lemma eight_work : serves (map atRow samples).
Proof.
  intros i cap. pose proof (proj1 (forallb_forall _ _) sufficient i ltac:(apply in_seq;lia)) as H.
  apply existsb_exists in H;destruct H as [j [m lt]].
  rewrite andb_true_iff,!Nat.leb_le in lt. assert (u:j<=184) by (cbn [samples In] in m;lia).
  exists (atRow j);split;[apply in_map;easy|].
  exact (restrict _ _ _ _ _ (proj1 (quote_row j u)) (proj2 lt) (proj1 lt)).
Qed.
Lemma split_pair n i j (x:In i anchors) (y:In j anchors)
    (a:reads n (166-i) i) (b:reads n (166-j) j) (lt:i<j) : False.
Proof.
  pose proof (proj1 (forallb_forall _ _) wide _ x) as T.
  apply forallb_forall with (x:=j) in T;[|easy].
  rewrite (proj2 (Nat.ltb_lt _ _) lt) in T;cbn [negb orb] in T;apply Nat.ltb_lt in T.
  assert (hi:j<=184) by (cbn [anchors In] in y;lia).
  assert (h:possible (166-i) j) by (exists n;exact (conj (proj1 b) (proj2 a))).
  pose proof (proj1 (proj2 (proj2 (quote_row j hi)) _) h);lia.
Qed.

Lemma many xs J (nd:NoDup J) (subset:incl J anchors)
 (yes:forall d,In d J -> exists n,In n xs /\ reads n (166-d) d) :
    length J<=length xs.
Proof.
  revert xs yes. induction nd as [|i J out nd IH];intros xs yes;[cbn;lia|].
  destruct (yes _ (or_introl eq_refl)) as [n [m h]].
  specialize (IH ltac:(intros j e;apply subset;right;easy) (remove Nat.eq_dec n xs)).
  assert (A:length J<=length (remove Nat.eq_dec n xs)).
  { apply IH. intros j t. destruct (yes j (or_intror t)) as [p [u v]].
    exists p;split;[|easy]. apply in_in_remove;[|easy]. intros ->.
    pose proof (subset i (or_introl eq_refl)) as I0.
    pose proof (subset j (or_intror t)) as J0.
    destruct (Nat.lt_trichotomy i j) as [lt|[e|lt]].
    - exact (split_pair _ _ _ I0 J0 h v lt).
    - subst;easy.
    - exact (split_pair _ _ _ J0 I0 v h lt). }
  pose proof (@remove_length_lt _ Nat.eq_dec xs n m). cbn [length];lia.
Qed.
Theorem cover_price b : (exists xs,serves xs /\ length xs<=b) <-> 8<=b.
Proof.
  split.
  - intros [xs [ok h]]. assert (nd:NoDup anchors).
    { assert (T:nodup Nat.eq_dec anchors=anchors) by (vm_compute;reflexivity).
      rewrite <-T;apply NoDup_nodup. }
    pose proof (many xs anchors nd (incl_refl _)
       ltac:(intros d m;apply ok;cbn [anchors In] in m;lia)) as price.
    change (8<=length xs) in price;lia.
  - intro h;exists (map atRow samples);split;[exact eight_work|rewrite length_map;exact h].
Qed.

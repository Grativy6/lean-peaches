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
Require Import WidthPrice.

Local Open Scope nat_scope.
Lemma at_most : forallb (fun d=>best d+d<=?198) (seq 0 167)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem span n h d (cap:d<=166) (ok:reads n h d) : h+d<=198.
Proof.
  pose proof (proj1 (forallb_forall _ _) at_most d ltac:(apply in_seq;lia)) as T.
  cbv beta in T;apply Nat.leb_le in T.
  pose proof (proj1 (proj2 (proj2 (quote_row d ltac:(lia))) h) (ex_intro _ n ok));lia.
Qed.
Theorem range_one n i j (a:i<=166) (b:j<=166)
   (x:reads n (166-i) i) (y:reads n (166-j) j) : j<=i+32.
Proof. pose proof (span n (166-i) j b (conj (proj1 y) (proj2 x)));lia. Qed.
Lemma top104 : best 104=94.
Proof. vm_compute;reflexivity. Qed.
Theorem thirty_three d (lo:72<=d) (hi:d<=104) : reads (atRow 104) (166-d) d.
Proof. apply (restrict _ _ _ _ _ (proj1 (quote_row 104 ltac:(lia))));[rewrite top104;lia|easy]. Qed.

Local Open Scope Z_scope.
Definition picked : Z :=
  71270956347639663183344833735945298490015588005028887247722737190794347750096912.

Lemma measure : let t:=countAt picked in
   t mod bankValue=goal mod bankValue /\
   goal<t /\ t<roof 90 /\ roof 91<=t /\ t mod bits 84=0 /\ t mod bits 85<>0 /\
   t mod 83=49.
Proof.
  assert (T:let t:=countAt picked in
   (t mod bankValue=?goal mod bankValue) &&
   (goal<?t) && (t<?roof 90) && (roof 91<=?t) && (t mod bits 84=?0) &&
   negb (t mod bits 85=?0) && (t mod 83=?49) = true) by (vm_compute;reflexivity).
  cbv zeta in T |- *.
  destruct (proj1 (andb_true_iff _ _) T) as [u G].
  destruct (proj1 (andb_true_iff _ _) u) as [v F].
  destruct (proj1 (andb_true_iff _ _) v) as [w E].
  destruct (proj1 (andb_true_iff _ _) w) as [x D].
  destruct (proj1 (andb_true_iff _ _) x) as [y C].
  destruct (proj1 (andb_true_iff _ _) y) as [A B].
  apply Z.ltb_lt in B,C. apply Z.leb_le in D. apply Z.eqb_eq in A,E,G.
  apply negb_true_iff in F;apply Z.eqb_neq in F.
  exact (conj A (conj B (conj C (conj D (conj E (conj F G)))))).
Qed.
Lemma same_pick : countAt picked=value (Z.to_nat picked).
Proof. rewrite <-counted,Z2Nat.id by (unfold picked;lia);easy. Qed.
Lemma extra_zero : countAt (row (pick 184)) mod bits 185=0.
Proof. vm_compute;reflexivity. Qed.
Lemma real_row : 0<=row (pick 184).
Proof. apply Z.leb_le;vm_compute;reflexivity. Qed.

Lemma target83 : goal mod 83=30.
Proof. vm_compute;reflexivity. Qed.
Lemma missing : forallb (fun i=>negb (smallValue 83 i=?30)) (seq 0 83)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque picked countAt goal bits bankValue roof value.
Local Open Scope nat_scope.

Theorem one_sample d (cap:d<=166) :
   reads (Z.to_nat picked) (166-d) d <-> 76<=d<=84.
Proof.
  pose proof measure as T. cbv zeta in T;rewrite same_pick in T.
  destruct T as [A [B [C [D [E [F _]]]]]].
  apply Z.mod_divide in E;[|apply nonzero]. split.
  - intros [[_ [_ z]] [_ t]]. split.
    + destruct (le_dec 76 d);[easy|]. pose proof (smaller 91 (166-d) ltac:(lia));lia.
    + destruct (le_dec d 84);[easy|]. exfalso;apply F.
      apply Z.mod_divide;[apply nonzero|exact (desc 85 d _ ltac:(lia) z)].
  - intros [a b]. split.
    + exact (conj (paid _ A) (conj B (desc d 84 (Z.to_nat picked) b E))).
    + split;[lia|exact (Z.lt_le_trans _ _ _ C (smaller (166-d) 90 ltac:(lia)))].
Qed.

Lemma last_split : reads (atRow 184) 0 185.
Proof.
  pose proof (restrict _ _ _ 0 184 (proj1 (quote_row 184 ltac:(lia))) (Nat.le_0_l _) (Nat.le_refl _)) as h.
  refine (conj (conj (proj1 (proj1 h)) (conj (proj1 (proj2 (proj1 h))) _)) (proj2 h)).
  unfold zeroAt. apply Z.mod_divide;[apply nonzero|]. unfold atRow.
  rewrite <-counted,Z2Nat.id by exact real_row;exact extra_zero.
Qed.
Lemma two_gaps : forallb (fun i=> Bool.eqb (best i <? 185-i) ((i=?21)||(i=?117))) (seq 0 185)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fails_at d (cap:d<=185) : ~possible (185-d) d <-> d=21 \/ d=117.
Proof.
  destruct (Nat.eq_dec d 185) as [->|ne].
  - split;[intro h;exfalso;apply h;exists (atRow 184);exact last_split|intros;lia].
  - pose proof (proj1 (forallb_forall _ _) two_gaps d ltac:(apply in_seq;lia)) as T.
    cbv beta in T;rewrite Bool.eqb_true_iff in T.
    rewrite (proj2 (proj2 (quote_row d ltac:(lia))) (185-d)),<-Nat.lt_nge,
      <-Nat.ltb_lt,T,orb_true_iff,!Nat.eqb_eq;easy.
Qed.
Lemma impossible_at n b (res:(2^Z.of_nat b mod 83=30)%Z) : R.ways n 16 mod 83<>2^b mod 83.
Proof.
  intro h. pose proof (proj1 (forallb_forall _ _) missing (n mod 83)
   ltac:(apply in_seq;pose proof (Nat.mod_upper_bound n 83 ltac:(lia));lia)) as bad.
  cbv beta in bad;rewrite negb_true_iff,Z.eqb_neq in bad;apply bad.
  rewrite get by lia. unfold val. change (Z.of_nat (R.ways (n mod 83) 16) mod Z.of_nat 83=30)%Z.
  rewrite <-Nat2Z.inj_mod,<- (row_digit 83 n 16 ltac:(apply prime_test;vm_compute;easy) ltac:(lia)),h.
  rewrite Nat2Z.inj_mod,Nat2Z.inj_pow;exact res.
Qed.

Lemma impossible n : R.ways n 16 mod 83<>2^4200 mod 83.
Proof. exact (impossible_at n 4200 target83). Qed.

Theorem sharp_all w : imitates 82 w <-> w<=184.
Proof.
  split.
  - intro H;destruct (le_dec w 184) as [yes|no];[easy|].
    destruct (H 164 21 ltac:(lia)) as [n h].
    pose proof (proj1 (same_question n 164 21 ltac:(lia)) h) as p.
    pose proof (proj1 (proj2 (proj2 (quote_row 21 ltac:(lia))) 164) (ex_intro _ n p)) as u.
    rewrite fails in u;lia.
  - intros cap h d hd. destruct (proj2 (sharp w) cap h d hd) as [n hit].
    exists n;exact (proj2 (same_question _ _ d ltac:(lia)) hit).
Qed.
Theorem price_at Q : imitates Q 166 <-> Q<83.
Proof.
  split.
  - intro p;destruct (lt_dec Q 83) as [yes|no];[easy|].
    destruct (p 83 83 ltac:(lia)) as [n [H _]]. exfalso;apply (impossible n).
    apply H;[apply prime_test;vm_compute;reflexivity|lia|lia].
  - intros l h d v. destruct (proj2 (sharp_all 166) ltac:(lia) h d v) as [n [H k]].
    exists n;split;[exact (down 82 Q _ _ H ltac:(lia))|exact k].
Qed.

From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import DialTable QuotientTen AnyPrecision ShortSeven.
Open Scope nat_scope.

Definition neN (a b : nat) := a <> b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition plusN (a b : nat) := a+b.
Definition minusN (a b : nat) := a-b.
Definition timesN (a b : nat) := a*b.
Definition Num := Z.
Definition allU (f:Num->Prop) := forall u, f u.
Definition someU (f:Num->Prop) := exists u, f u.
Definition pos (u:Num) := (0<u)%Z.
Definition oddU := Z.Odd.
Definition offset n u := (0<u /\ Z.Odd u /\ 15*u<scale n)%Z.
Definition modulus h M := (scale h*M)%Z.
Definition same d (j:Num) := (j mod scale d=54351 mod scale d)%Z.
Definition inRange j := (j<=46111)%Z.
Definition rival : Num := 6735%Z.
Definition unpaid n u d := forall t, ~ (scale n^2 * scale d | cost (scale n) u t)%Z.
Definition half m t := (Z.of_nat t<=scale (m-1))%Z.
Definition localInputs (loss:nat->nat->Prop) (clue:nat->nat->nat->Prop) :=
  forall m t, 28<=m -> half m t ->
  (loss m t -> exists i, 4<=i /\ clue m t i) /\
  (clue m t 7 -> exists u S debt, offset (m-2) u /\ packet m u S debt /\
     (scale (debt+(3*m+6)) | S (stop m))%Z).
Definition onInputs (P:(nat->nat->Prop)->(nat->nat->nat->Prop)->Prop) :=
  forall loss clue, localInputs loss clue -> P loss clue.

Definition Candidate : nat -> Num -> Prop :=
fun d j => both (pos j) (both (inRange j) (same d j))
.

Definition Fixed : nat -> Prop :=
fun d => someN (fun h => someU (fun M => both (pos M) (both (oddU M)
  (someN (fun floor => allN (fun n => allU (fun u => allU (fun j =>
    implies (leN floor n) (implies (offset n u) (implies (Candidate d j)
      (negP (agrees (modulus h M) n u j))))))))))))
.

Definition PlainLaw : Prop :=
allN (fun d => iffP (negP (someU (fun j => Candidate d j))) (leN 16 d))
.

Definition TenLaw : Prop :=
allN (fun n => allU (fun u => allU (fun j =>
  implies (Candidate 10 j) (negP (agrees budget n u j)))))
.

Definition NineLaw : Prop :=
allU (fun M => allN (fun h => allN (fun floor => implies (pos M) (implies (oddU M)
  (someN (fun n => someU (fun u =>
    both (leN floor n) (both (offset n u) (both (Candidate 9 rival)
      (agrees (modulus h M) n u rival))))))))))
.

Definition SharpLaw : Prop :=
allN (fun d => iffP (Fixed d) (leN 10 d))
.

Definition ChargeLaw : Prop :=
allN (fun n => allU (fun u => implies (leN 16 n) (implies (offset n u)
  (unpaid n u 10))))
.

Definition CutLaw : Prop :=
allN (fun m => implies (leN 28 m) (ltN (stop m) (plusN (timesN 5 m) 7)))
.

Definition ShortLaw : Prop :=
allN (fun m => allU (fun u => allN (fun j =>
  implies (leN 28 m) (implies (offset (minusN m 2) u)
    (implies (leN (stop m) j) (implies (leN j (plusN (timesN 5 m) 7))
      (rejects m u j (plusN (timesN 3 m) 6))))))))
.

Definition OriginalLaw : Prop :=
onInputs (fun loss witness => allN (fun m => allN (fun t =>
  implies (leN 28 m) (implies (half m t) (implies (loss m t)
    (someN (fun i => both (neN i 7) (both (leN 4 i) (witness m t i)))))))))
.

Definition ExclusionLaw : Prop :=
onInputs (fun _ witness => allN (fun m => allN (fun t => allN (fun i =>
  implies (leN 28 m) (implies (half m t) (implies (leN 4 i)
    (implies (witness m t i) (neN i 7))))))))
.

Lemma weaker h d j (le:h<=d) (same_d:same d j) : same h j.
Proof.
  unfold same in *.
  assert (nz:scale d<>0%Z) by (pose proof (grows d);lia).
  assert (lo:scale h<>0%Z) by (pose proof (grows h);lia).
  assert (dv:(scale d|j-54351)%Z).
  { apply Z.mod_divide;[assumption|]. rewrite Zminus_mod,same_d,Z.sub_diag.
    apply Z.mod_0_l;assumption. }
  destruct (Z.divide_trans _ _ _ (earlier _ _ le) dv) as [x eq].
  replace j with (54351+x*scale h)%Z by lia.
  apply Z.mod_add;assumption.
Qed.

Theorem plain_law : PlainLaw.
Proof.
  intro d. split.
  - intro no. unfold leN.
    destruct (Nat.le_gt_cases 16 d) as [ok|low];[assumption|].
    exfalso. apply no. exists 21583%Z. unfold Candidate,both,pos,inRange.
    split;[lia|]. split; [lia|].
    exact (weaker d 15 21583%Z ltac:(lia) eq_refl).
  - intros large [j [lo [hi last]]].
    pose proof (weaker 16 d j large last) as exact.
    change (j mod 65536=54351)%Z in exact.
    unfold pos in lo. unfold inRange in hi.
    rewrite Z.mod_small in exact by lia. lia.
Qed.

Theorem ten_law : TenLaw.
Proof.
  intros n u j [lo [hi last]]. exact (ten n u j lo hi last).
Qed.

Theorem nine_law : NineLaw.
Proof.
  intros M h floor live odd.
  destruct (nine M live odd h floor) as [n [u [late [positive [parity [short balance]]]]]].
  exists n,u. split;[assumption|]. split.
  - exact (conj positive (conj parity short)).
  - split;[|exact balance].
    unfold Candidate,both,pos,inRange,rival. split;[lia|split;[lia|reflexivity]].
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  intro d. split.
  - intros [h [M [live [odd [floor escape]]]]].
    destruct (Nat.le_gt_cases 10 d) as [high|low];[exact high|].
    destruct (nine_law M h floor live odd) as
       [n [u [late [ok [[lo [hi last]] pay]]]]].
    exfalso. apply (escape n u rival late ok);[|exact pay].
    exact (conj lo (conj hi (weaker d 9 rival ltac:(lia) last))).
  - intro high. exists 0,budget. split.
    + unfold pos,budget;lia.
    + split.
      * exists 8253587129287%Z; reflexivity.
      * exists 0. intros n u j _ _ [lo [hi last]].
        exact (ten_law n u j (conj lo (conj hi (weaker 10 d j high last)))).
Qed.

Theorem charge_law : ChargeLaw.
Proof. intros n u late [live [_ short]] t. exact (no_charge n u t late live short). Qed.

Theorem cut_law : CutLaw.
Proof. exact small. Qed.

Theorem short_law : ShortLaw.
Proof.
  intros m u j late [live [_ short]] low high.
  exact (shorter m u j late live short (conj low high)).
Qed.

Lemma not_seven loss witness (given:localInputs loss witness) m t i
    (late:28<=m) (fit:half m t) (observed:witness m t i) : i<>7.
Proof.
  intro eq. subst i.
  destruct (proj2 (given m t late fit) observed) as [u [S [debt [off [data paid]]]]].
  exact (short_law m u (stop m) late off (Nat.le_refl _)
    (Nat.lt_le_incl _ _ (cut_law m late)) S debt data paid).
Qed.

Theorem original_law : OriginalLaw.
Proof.
  intros loss witness given m t late fit failed.
  destruct (proj1 (given m t late fit) failed) as [i [above seen]].
  exists i. exact (conj (not_seven _ _ given m t i late fit seen) (conj above seen)).
Qed.

Theorem exclusion_law : ExclusionLaw.
Proof.
  intros loss witness given m t i late fit _ seen.
  exact (not_seven _ _ given m t i late fit seen).
Qed.

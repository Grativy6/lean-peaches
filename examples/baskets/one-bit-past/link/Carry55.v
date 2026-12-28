From Stdlib Require Import Arith Lia List.
Import ListNotations.
Require Import RunNames LineItems Read55.
Require OnePast TotalFirst.

Definition timeBy : View :=
fun _ => three
.

Definition suffix : View :=
TotalFirst.Least six counts0 timeBy
.

Definition pre : View :=
TotalFirst.Place five suffix
.

Definition oldCode : Prop :=
TotalFirst.Code five six counts0 timeBy suffix pre
.

Definition sameBook : Prop :=
allN (fun i => allN (fun x => implies (ltN i five) (implies (ltN x (counts0 i))
  (eqN (words0 i x) (TotalFirst.Word suffix pre i x)))))
.

Definition paused : Prop :=
allN (fun i => allN (fun x => allN (fun y =>
  implies (ltN i five) (implies (ltN x (counts0 i)) (implies (ltN y (counts0 i))
  (eqN (TotalFirst.Head suffix i (words0 i x)) (TotalFirst.Head suffix i (words0 i y))))))))
.

Definition pastStop : Prop :=
both (eqN (OnePast.Seen five counts0 (Early 8 words0)) 48)
  (both (eqN (OnePast.Differences (counts0 two) (Early 8 words0 two)) 16)
    (both (eqN (OnePast.Differences (counts0 three) (Early 8 words0 three)) 32)
      (OnePast.allMatrix (fun u => OnePast.allMatrix (fun v =>
        implies (OnePast.Letters five 8 8 counts0 u v)
          (leN 48 (OnePast.Seen five counts0 u)))))))
.

Definition extraBit : Prop :=
both (deny (OnePast.Quiet five six three counts0))
  (OnePast.Quiet five 7 three counts0)
.

Theorem old_code : oldCode.
Proof.
  apply (proj2 (TotalFirst.construction_law five six counts0 timeBy)).
  split;[exact positive_0|]. change (56<=64). lia.
Qed.

Theorem same_book : sameBook.
Proof.
  assert (check:allTests 5 (fun i => allTests (counts0 i) (fun x =>
      sameN (words0 i x) (TotalFirst.Word suffix pre i x)))=true) by reflexivity.
  intros i x hi hx. apply Nat.eqb_eq.
  exact (proj1 (allTests_iff _ _) (proj1 (allTests_iff _ _) check i hi) x hx).
Qed.

Theorem pause_check : paused.
Proof.
  intros i x y hi hx hy.
  pose proof (same_book i x hi hx) as a. pose proof (same_book i y hi hy) as b.
  unfold eqN in a,b. rewrite a,b.
  exact (TotalFirst.same_law _ _ _ _ _ _ i x y old_code hi hx hy).
Qed.

Theorem fixed_check : pastStop.
Proof.
  destruct obs_0 as [_ [_ [same scores]]]. split;[exact same|].
  split;[exact (scores 2 (ltac:(lia)))|]. split;[exact (scores 3 (ltac:(lia)))|].
  exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 limits_0)))))).
Qed.

Theorem extra_check : extraBit.
Proof.
  split.
  - intro h.
    destruct (proj1 (OnePast.quiet_law _ _ _ _) h) as [_ [_ [_ bound]]].
    assert (bad:10<=8) by exact (bound 2 (ltac:(change (2<5);lia))). lia.
  - apply (proj2 (OnePast.quiet_law _ _ _ _)).
    split;[change (3<=7);lia|]. split;[exact positive_0|]. split;[change (5<=8);lia|].
    intros i l. change (i<5) in l. change (counts0 i<=16).
    destruct i as [|[|[|[|[|i]]]]];vm_compute in *;lia.
Qed.

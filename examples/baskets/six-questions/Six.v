From Stdlib Require Import Arith List Bool Lia.
Require Import RunNames Printer Overlap ThirdChoice Board Grouping Cases Bottleneck.

Definition allList (p : list nat -> Prop) := forall xs, p xs.
Definition size (xs : list nat) := length xs.
Definition Room : nat -> Prop :=
fun budget => somePlan (fun t => someSheet (fun f => someSheet (fun g =>
  both (leN (depth t) budget) (both (Correct three t) (Guaranteed three t three f g)))))
.

Definition BottleneckLaw : Prop :=
allN (fun d => allPlan (fun t => allList (fun x =>
  implies (Domain x) (implies (Good t x) (implies (leN (depth t) (successor d))
    (leN (size x) (power d)))))))
.

Definition FiveLaw : Prop :=
deny (Room five)
.

Definition SixLaw : Prop :=
allN (fun budget => iffP (Room budget) (leN six budget))
.

Theorem bottleneck_law : BottleneckLaw.
Proof.
  intros d t x domain ok budget.
  exact (capacity d t x domain ok ltac:(unfold leN,successor in budget;lia)).
Qed.

Theorem five_law : FiveLaw.
Proof.
  intros [t [f [g [time [valid room]]]]].
  destruct (generated t f g room 9 board (opening t valid)) as [u [m intact]].
  assert (domain : Domain axis).
  { split. exact (seq_NoDup 8 0). exact (incl_refl _). }
  exact (impossible 2 t axis u domain (fun i _ j _ => valid (digit i) (digit (7-j)))
      intact time (covered u m)).
Qed.

Theorem six_law : SixLaw.
Proof.
  intro budget. split.
  - intros [t [f [g [time [valid room]]]]].
    change (6<=budget). unfold leN in time.
    destruct (Nat.le_gt_cases 6 budget) as [yes|no]. assumption.
    exfalso. apply five_law. exists t,f,g. split.
    + change (depth t<=5). lia.
    + exact (conj valid room).
  - intro enough. exists ThirdChoice.Tree,leftSheet,rightSheet.
    exact (conj enough (conj verdict_law three_law)).
Qed.

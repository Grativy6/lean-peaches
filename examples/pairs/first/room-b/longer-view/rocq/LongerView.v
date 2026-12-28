From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import WholeNumbers BitLength StretchAgain TwoScales Metered PanelSize.
Open Scope nat_scope.

Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition nextN (a : nat) := S a.
Definition data := Metered.Counts.
Definition lastBound := PanelSize.high_cost.
Definition hits := Metered.paid.
Definition extra := Metered.other.
Definition halfwayRow k n := n=2*k+1.
Definition legacy (k n:nat) := n=2*k+1 \/
  (3*(Z.of_nat k+1)<Z.of_nat n /\ (Z.of_nat k)^2<2^46*Z.of_nat n)%Z.
Definition wide k n := (2^511<=Z.of_nat n \/ 2^279<=Z.of_nat k)%Z.
Definition inside k n := (3*(Z.of_nat k+1)<Z.of_nat n /\ (Z.of_nat k)^2<broad*Z.of_nat n)%Z.
Definition below k n c := ((Z.of_nat k)^2<Z.of_nat c*Z.of_nat n)%Z.
Definition localTest k n := (2^511<=Z.of_nat n \/ ticket broad 512<=Z.of_nat k)%Z.
Definition first c := WholeNumbers.uniform WholeNumbers.first (Z.of_nat c).
Definition second c := WholeNumbers.uniform WholeNumbers.second (Z.of_nat c).
Definition transfers c h k := sufficient (Z.of_nat c) (Z.of_nat h) (Z.of_nat k).
Definition buys c h k := (ticket (Z.of_nat c) (Z.of_nat h)<=Z.of_nat k)%Z.
Definition enough c h k := (Z.of_nat c*edge (Z.of_nat h)<=(Z.of_nat k)^2)%Z.
Definition entered t k := (PanelSize.start t<=Z.of_nat k)%Z.
Definition rangeBound t k n := (Z.of_nat n<=Z.of_nat t*(Z.of_nat k)^2)%Z.
Definition earlier t := (PanelSize.start t<=2^(original t/2+4) /\ PanelSize.start t<2^original t)%Z.
Definition eventual t := exists B:nat, forall k n, B<=k -> rangeBound t k n ->
    (hits n k <-> halfwayRow k n).
Definition boxed t k n := (Z.of_nat k<PanelSize.start t /\
    Z.of_nat n<=Z.of_nat t*(PanelSize.start t-1)^2)%Z.

Definition GapLaw : Prop :=
implies data (allN (fun k => allN (fun n =>
  implies (ltN 0 k) (implies (hits n k) (legacy k n)))))
.

Definition LongLaw : Prop :=
implies data (allN (fun k => allN (fun n =>
  implies (extra k n) (implies (wide k n) (below k n 256)))))
.

Definition ShortLaw : Prop :=
implies data (allN (fun k => allN (fun n =>
  implies (extra k n) (inside k n))))
.

Definition MovingLaw : Prop :=
implies data (allN (fun k => allN (fun n =>
  implies (extra k n) (implies (localTest k n) (below k n 144)))))
.

Definition FirstLaw : Prop :=
allN (fun c => iffP (first c) (leN 241 c))
.

Definition SecondLaw : Prop :=
allN (fun c => iffP (second c) (leN 144 c))
.

Definition LengthLaw : Prop :=
allN (fun c => allN (fun h => allN (fun k => implies (ltN 0 c)
  (implies (leN 2 h) (iffP (transfers c h k) (buys c h k))))))
.

Definition EdgeLaw : Prop :=
allN (fun c => allN (fun h => allN (fun k => implies (ltN 0 c)
  (implies (leN 2 h) (iffP (buys c h k) (enough c h k))))))
.

Definition PencilLaw : Prop :=
both (negP (buys 144 15 1535)) (buys 144 15 1536)
.

Definition EarlierLaw : Prop :=
allN (fun t => earlier t)
.

Definition OriginalLaw : Prop :=
implies data (implies lastBound (allN (fun t => eventual t)))
.

Definition ReadyLaw : Prop :=
implies data (implies lastBound (allN (fun t => allN (fun k => allN (fun n =>
   implies (entered t k) (implies (rangeBound t k n) (iffP (hits n k) (halfwayRow k n))))))))
.

Definition ConfinedLaw : Prop :=
implies data (implies lastBound (allN (fun t => allN (fun k => allN (fun n =>
   implies (hits n k) (implies (negP (halfwayRow k n)) (implies (rangeBound t k n) (boxed t k n))))))))
.

Theorem gap_law : GapLaw.
Proof. exact Metered.basic. Qed.

Theorem long_law : LongLaw.
Proof.
  intros h k n more big. pose proof (Metered.improved h k n more big).
  unfold below. rewrite Z.pow_2_r in *. change (Z.of_nat 256) with 256%Z. lia.
Qed.

Theorem short_law : ShortLaw.
Proof. intros h k n more;exact (conj (Metered.past k n more) (Metered.general h k n more)). Qed.

Theorem moving_law : MovingLaw.
Proof. exact Metered.front. Qed.

Theorem first_law : FirstLaw.
Proof. intro c. unfold first,iffP,leN. rewrite first_sharp;lia. Qed.

Theorem second_law : SecondLaw.
Proof. intro c. unfold second,iffP,leN. rewrite second_sharp;lia. Qed.

Theorem length_law : LengthLaw.
Proof. intros c h k pos hi. unfold leN in hi;unfold ltN in pos. apply exactly;lia. Qed.

Theorem edge_law : EdgeLaw.
Proof. intros c h k pos hi. unfold leN in hi;unfold ltN in pos. apply exact_ticket;lia. Qed.

Theorem pencil_law : PencilLaw.
Proof. unfold PencilLaw,both,negP,buys. vm_compute;split;congruence. Qed.

Theorem earlier_law : EarlierLaw.
Proof. exact PanelSize.saving. Qed.

Theorem original_law : OriginalLaw.
Proof. intros h last t. exact (PanelSize.eventual t h last). Qed.

Theorem ready_law : ReadyLaw.
Proof. intros h last t k n. exact (PanelSize.ready t k n h last). Qed.

Theorem confined_law : ConfinedLaw.
Proof. intros h last t k n. exact (PanelSize.fits_box t k n h last). Qed.

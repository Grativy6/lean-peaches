From Stdlib Require Import ZArith Arith Lia.
Require PolynomialRows ForkCases ForkRead ForkReality PriceFork.
Open Scope nat_scope.
Definition allN (p:nat->Prop) := forall x,p x.
Definition someN (p:nat->Prop) := exists x,p x.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition iffP (p q:Prop) := p <-> q.
Definition eqN (x y:nat) := x=y.
Definition ltN (x y:nat) := x<y.
Definition leN (x y:nat) := x<=y.
Definition remN := Nat.modulo.
Definition addN := Nat.add.
Definition subN := Nat.sub.
Definition mulN := Nat.mul.
Definition divN := Nat.div.
Definition bits n := 2^n.
Definition inClass k := (Z.of_nat k mod ForkCases.stride=ForkCases.B)%Z.
Definition lower k := (Z.of_nat k mod PolynomialRows.bits 47=ForkCases.B)%Z.
Definition indexParent k s := ForkRead.mark k ForkCases.A 47 s.
Definition indexLeft k s := ForkRead.mark k ForkCases.A 48 s.
Definition noLoss := ForkRead.clean.
Definition input := ForkRead.input.
Definition degrees := ForkRead.shows.
Definition decode := ForkRead.decode.
Definition populated := PriceFork.occupied.
Definition twoCounts := PriceFork.roots.

Definition total : nat -> nat :=
  fun t => addN (divN (addN t 1) 2) 1
.

Definition west : nat -> nat :=
  fun t => addN (divN (addN t 3) 4) (subN 1 (remN t 2))
.

Definition east : nat -> nat :=
  fun t => addN (divN (addN t 1) 4) (remN t 2)
.

Definition sameBag : nat -> nat -> Prop :=
  fun t u => either
    (both (eqN (west t) (west u)) (eqN (east t) (east u)))
    (both (eqN (west t) (east u)) (eqN (east t) (west u)))
.

Definition slot : nat -> nat -> Prop :=
  fun t j => either (eqN j t) (ltN (mulN 2 j) t)
.

Definition separates : nat -> nat -> Prop :=
  fun t m => allN (fun i => allN (fun j =>
    given (slot t i) (given (slot t j)
    (given (eqN (remN i m) (remN j m)) (eqN i j)))))
.

Definition enough : nat -> nat -> Prop :=
  fun t w => allN (fun i => allN (fun j =>
    given (populated t i) (given (populated t j)
    (given (eqN (remN i (bits w)) (remN j (bits w))) (eqN i j)))))
.

Definition OriginalLaw : Prop :=
  allN (fun k => given (inClass k) (
    both (indexParent k 2) (both (noLoss k) (iffP (indexLeft k 2) (lower k)))))
.

Definition InputsLaw : Prop :=
  allN (fun k =>
    iffP (inClass k) (someN (fun t => eqN k (input t))))
.

Definition ReportLaw : Prop :=
  allN (fun t =>
    degrees (input t) (total t) (west t) (east t))
.

Definition ForcedLaw : Prop :=
  allN (fun t => allN (fun p => allN (fun l =>
    allN (fun r => given (degrees (input t) p l r) (
    both (eqN p (total t)) (both (eqN l (west t)) (eqN r (east t))))))))
.

Definition BalanceLaw : Prop :=
  allN (fun t =>
    eqN (addN (west t) (east t)) (total t))
.

Definition FlagLaw : Prop :=
  allN (fun t =>
    iffP (ltN (east t) (west t)) (eqN (remN t 2) 0))
.

Definition TieLaw : Prop :=
  allN (fun t =>
    iffP (eqN (west t) (east t)) (eqN (remN t 4) 1))
.

Definition OrderedLaw : Prop :=
  allN (fun t =>
    eqN (decode (west t) (east t)) t)
.

Definition ReturnLaw : Prop :=
  allN (fun k => allN (fun p => allN (fun l =>
    allN (fun r => given (inClass k) (given (degrees k p l r) (
    eqN (input (decode l r)) k))))))
.

Definition ParentLaw : Prop :=
  allN (fun t => allN (fun u => given (ltN t u) (
    iffP (eqN (total t) (total u)) (both (eqN (remN t 2) 1) (eqN u (addN t 1))))))
.

Definition OneBitLaw : Prop :=
  allN (fun w =>
    iffP (allN (fun i => allN (fun j => given (eqN (total i) (total j))
      (given (eqN (remN i (bits w)) (remN j (bits w))) (eqN i j))))) (leN 1 w))
.

Definition SortedLaw : Prop :=
  allN (fun t => allN (fun u => given (ltN t u) (
    iffP (sameBag t u) (both (eqN (remN t 4) 3) (eqN u (addN t 1))))))
.

Definition RootsLaw : Prop :=
  allN (fun t => allN (fun l => allN (fun r =>
    given (ltN t 8) (
    iffP (twoCounts t l r) (both (eqN l (west t)) (eqN r (east t)))))))
.

Definition SwappedLaw : Prop :=
  allN (fun t => allN (fun u => given (ltN t u) (
    given (ltN u 8) (
    iffP (both (eqN (west t) (east u)) (eqN (east t) (west u))) (both (eqN t 3) (eqN u 4))))))
.

Definition RosterLaw : Prop :=
  allN (fun t => allN (fun j => given (ltN t 8) (
    iffP (populated t j) (slot t j))))
.

Definition RemainderLaw : Prop :=
  allN (fun t => allN (fun m => given (ltN 0 m) (
    iffP (separates t m) (ltN t m))))
.

Definition MinimumLaw : Prop :=
  allN (fun t => allN (fun w => given (ltN t 8) (
    iffP (enough t w) (ltN t (bits w)))))
.

Theorem original_law : OriginalLaw.
Proof.
  exact ForkRead.original.
Qed.

Theorem inputs_law : InputsLaw.
Proof.
  exact ForkRead.class_of.
Qed.

Theorem report_law : ReportLaw.
Proof.
  exact ForkRead.numbers.
Qed.

Theorem forced_law : ForcedLaw.
Proof.
  exact ForkRead.only.
Qed.

Theorem balance_law : BalanceLaw.
Proof.
  intro t. exact (proj1 (ForkRead.measures t)).
Qed.

Theorem flag_law : FlagLaw.
Proof.
  intro t. exact (proj1 (proj2 (ForkRead.measures t))).
Qed.

Theorem tie_law : TieLaw.
Proof.
  intro t. exact (proj2 (proj2 (ForkRead.measures t))).
Qed.

Theorem ordered_law : OrderedLaw.
Proof.
  exact ForkRead.ordered.
Qed.

Theorem return_law : ReturnLaw.
Proof.
  exact ForkRead.named.
Qed.

Theorem parent_law : ParentLaw.
Proof.
  exact ForkRead.parent_pair.
Qed.

Theorem one_bit_law : OneBitLaw.
Proof.
  exact ForkRead.price.
Qed.

Theorem sorted_law : SortedLaw.
Proof.
  exact ForkRead.exchange.
Qed.

Theorem roots_law : RootsLaw.
Proof.
  exact PriceFork.actual.
Qed.

Theorem swapped_law : SwappedLaw.
Proof.
  exact PriceFork.exchange_small.
Qed.

Theorem roster_law : RosterLaw.
Proof.
  exact PriceFork.roster.
Qed.

Theorem remainder_law : RemainderLaw.
Proof.
  exact PriceFork.width_rule.
Qed.

Theorem minimum_law : MinimumLaw.
Proof.
  exact PriceFork.exact_price.
Qed.

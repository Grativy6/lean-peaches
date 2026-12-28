From Stdlib Require Import List Arith Lia.
Require DeeperRows FlatRoster GrowingLists FirstRow Fork820 SpareSlot SixQuestions TeachFour.
Local Open Scope nat_scope.
Definition Names := list nat.
Definition allN (p:nat->Prop) := forall i,p i.
Definition someN (p:nat->Prop) := exists i,p i.
Definition allL (p:Names->Prop) := forall xs,p xs.
Definition someL (p:Names->Prop) := exists xs,p xs.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition iffP (p q:Prop) := p <-> q.
Definition eqN (x y:nat) := x=y.
Definition leN (x y:nat) := x<=y.
Definition ltN (x y:nat) := x<y.
Definition either (p q:Prop) := p \/ q.
Definition neN (x y:nat) := x<>y.
Definition addN (x y:nat) := x+y.
Definition mulN (x y:nat) := x*y.
Definition power (k:nat) := 2^k.
Definition len := @length nat.
Definition nodup := @NoDup nat.
Definition containsN := @In nat.
Definition rangeN := seq 0.
Definition nilN := @nil nat.
Definition consN := @cons nat.
Definition negP (p:Prop) := ~p.
Definition divides := Nat.divide.
Definition prime := DeeperRows.prime.
Definition value := FlatRoster.value.
Definition cost := Fork820.price.
Definition Plan := nat->Names.
Definition Fees := nat->nat.
Definition Batch := list Names.
Definition someP (p:Plan->Prop) := exists f,p f.
Definition allF (p:Fees->Prop) := forall f,p f.
Definition someB (p:Batch->Prop) := exists w,p w.
Definition allB (p:Batch->Prop) := forall w,p w.
Definition panels := @length Names.
Definition has := @In Names.
Definition nilB := @nil Names.
Definition consB := @cons Names.

Definition inside : nat -> nat -> Prop :=
  fun n i => both (ltN 0 i) (ltN i n)
.

Definition valid : nat -> nat -> Names -> Prop :=
  fun n k xs => both (leN (len xs) k)
    (allN (fun i => given (containsN i xs) (inside n i)))
.

Definition serves : nat -> nat -> Names -> Prop :=
  fun n k ds => allL (fun xs => given (valid n k xs) (given (neN (value n xs) 1)
    (someN (fun p => both (containsN p ds) (both (prime p) (divides p (value n xs)))))))
.

Definition minimum : nat -> nat -> Names -> Prop :=
  fun n k ds => both (nodup ds) (both (serves n k ds)
    (allL (fun es => given (nodup es) (given (serves n k es) (leN (len ds) (len es))))))
.

Definition subset : Names -> Names -> Prop :=
  fun xs ys => allN (fun i => given (containsN i xs) (containsN i ys))
.

Definition growing : Plan -> Prop :=
  fun f => allN (fun i => allN (fun j => given (leN i j) (subset (f i) (f j))))
.

Definition chain : nat -> Prop :=
  fun n => someP (fun f => both (growing f) (allN (fun k => minimum n k (f k))))
.

Definition allowed : Fees -> Prop :=
  fun b => someP (fun f => both (growing f) (allN (fun k =>
    both (both (nodup (f k)) (serves 820 k (f k))) (leN (len (f k)) (b k)))))
.

Definition core : Names :=
  consN 2 (consN 5 (consN 7 (consN 41 (consN 43 nilN))))
.

Definition four : Names :=
  consN 269 (consN 271 (consN 809 (consN 811 nilN)))
.

Definition lesson : Names -> Prop :=
  fun xs => both (valid 820 3 xs) (both (neN (value 820 xs) 1)
    (allN (fun p => given (containsN p core) (negP (divides p (value 820 xs))))))
.

Definition reveals : Batch -> Prop :=
  fun w => allN (fun p => given (prime p)
    (iffP (allL (fun xs => given (has xs w) (divides p (value 820 xs)))) (containsN p four)))
.

Definition uses : Batch -> Names -> Prop :=
  fun w ys => allN (fun i => iffP (containsN i ys)
    (someL (fun xs => both (has xs w) (containsN i xs))))
.

Definition teaches : Batch -> Names -> Prop :=
  fun w ys => both (allL (fun xs => given (has xs w) (lesson xs)))
    (both (reveals w) (uses w ys))
.

Definition possible : nat -> nat -> Prop :=
  fun e u => someB (fun w => someL (fun ys =>
    both (leN (panels w) e) (both (leN (len ys) u) (teaches w ys))))
.

Definition smallBatch : Batch :=
  consB (consN 410 (consN 260 (consN 15 nilN)))
    (consB (consN 328 (consN 260 (consN 15 nilN)))
    (consB (consN 82 (consN 20 (consN 344 nilN))) nilB))
.

Definition wide : Names :=
  consN 15 (consN 20 (consN 82 (consN 260 (consN 328 (consN 344 (consN 410 nilN))))))
.

Definition smallStock : Names :=
  consN 15 (consN 41 (consN 82 (consN 164 (consN 260 (consN 410 nilN)))))
.

Definition longer : Batch :=
  consB (consN 15 (consN 260 (consN 41 nilN)))
    (consB (consN 15 (consN 260 (consN 82 nilN)))
    (consB (consN 15 (consN 260 (consN 164 nilN)))
    (consB (consN 15 (consN 260 (consN 410 nilN))) nilB)))
.

Definition FirstLaw : Prop :=
  both (both (leN 2 820) (negP (chain 820)))
    (allN (fun n => given (leN 2 n) (given (negP (chain n)) (leN 820 n))))
.

Definition EarlierLaw : Prop :=
  allN (fun n => given (leN 2 n) (given (ltN n 820) (
    chain n)))
.

Definition TableLaw : Prop :=
  allN (fun k =>
    both (eqN (cost 0) 1) (both (eqN (cost 1) 2) (both (eqN (cost 2) 4)
    (both (eqN (cost 3) 6) (both (eqN (cost 4) 9) (both (eqN (cost 5) 11)
    (eqN (cost (addN 6 k)) 12)))))))
.

Definition PriceLaw : Prop :=
  allN (fun k =>
    someL (fun ds => both (minimum 820 k ds) (eqN (len ds) (cost k))))
.

Definition ObstructionLaw : Prop :=
  allL (fun xs => allL (fun ys => given (serves 820 3 xs) (
    given (serves 820 4 ys) (given (subset xs ys) (
    either (leN 7 (len xs)) (leN 10 (len ys)))))))
.

Definition RepairLaw : Prop :=
  allF (fun b =>
    iffP (allowed b) (both (allN (fun k => leN (cost k) (b k)))
    (either (leN 7 (b 3)) (leN 10 (b 4)))))
.

Definition CandidatesLaw : Prop :=
  allN (fun p =>
    iffP (both (prime p) (serves 820 3 (consN p core))) (containsN p four))
.

Definition ShortLaw : Prop :=
  teaches smallBatch wide
.

Definition NarrowLaw : Prop :=
  teaches longer smallStock
.

Definition BillsLaw : Prop :=
  allB (fun w => allL (fun ys => given (teaches w ys) (
    both (leN 3 (panels w)) (both (leN 6 (len ys))
    (either (leN 4 (panels w)) (leN 7 (len ys)))))))
.

Definition FrontierLaw : Prop :=
  allN (fun e => allN (fun u =>
    iffP (possible e u) (both (leN 3 e) (both (leN 6 u)
    (either (leN 4 e) (leN 7 u))))))
.

Theorem first_law : FirstLaw.
Proof.
  exact FirstRow.first.
Qed.

Theorem earlier_law : EarlierLaw.
Proof.
  exact FirstRow.earlier.
Qed.

Theorem table_law : TableLaw.
Proof.
  intro k;repeat split;reflexivity.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intro k;exists (Fork820.choice k);exact (Fork820.exact_at k).
Qed.

Theorem obstruction_law : ObstructionLaw.
Proof.
  exact Fork820.incompatible.
Qed.

Theorem repair_law : RepairLaw.
Proof.
  exact SpareSlot.schedule.
Qed.

Theorem candidates_law : CandidatesLaw.
Proof.
  exact TeachFour.candidates.
Qed.

Theorem short_law : ShortLaw.
Proof.
  exact TeachFour.first.
Qed.

Theorem narrow_law : NarrowLaw.
Proof.
  exact TeachFour.second.
Qed.

Theorem bills_law : BillsLaw.
Proof.
  exact SixQuestions.prices.
Qed.

Theorem frontier_law : FrontierLaw.
Proof.
  exact TeachFour.optimal.
Qed.

From Stdlib Require Import Arith PeanoNat Lia.
Require Import RoundPrice Account.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allMap (f : (nat -> nat) -> Prop) := forall p, f p.
Definition someMap (f : (nat -> nat) -> Prop) := exists p, f p.
Definition plusN (a b : nat) := a+b.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition yesB := true.
Definition noB := false.
Definition power (m:nat) := 2^m.
Definition divide := Nat.div.
Definition onCounts (P:Row -> Prop) := forall c, inputs c -> P c.
Definition allTable (P:Table -> Prop) := forall a, P a.
Definition someTable (P:Table -> Prop) := exists a, P a.

Definition Split : (nat -> nat) -> nat -> nat -> Prop :=
fun c b m => allN (fun t => implies (leN t (span m))
  (both (eqN (gap c (plusN b (timesN (power m) t)))
             (plusN (gap c b) (timesN 2 (extra c b m t))))
    (leN (extra c b m t) (width c b))))
.

Definition Available : nat -> nat -> nat -> (nat -> nat) -> Prop :=
fun n u k p => someTable (fun a => serves n u k p a)
.

Definition Paced : nat -> nat -> nat -> (nat -> nat) -> Prop :=
fun n u k p => both (serves n u k p (tickets u p)) (evenAt n u p (tickets u p))
.

Definition EndMatch : nat -> nat -> (nat -> nat -> nat) -> (nat -> nat -> nat) -> Prop :=
fun n u a b => allN (fun j => implies (ltN j u) (eqN (load a n j) (load b n j)))
.

Definition Carries : nat -> nat -> (nat -> nat -> nat) -> (nat -> nat -> nat) -> (nat -> nat) -> Prop :=
fun n u a b f => allN (fun x => implies (ltN x u)
  (both (ltN (f x) u) (allN (fun i => implies (ltN i n) (eqN (a i x) (b i (f x)))))))
.

Definition OriginalLaw : Prop :=
onCounts (fun c => allN (fun b => eventually (fun m =>
  both (Split c b m) (price (span m) (width c b) (columns b) (moved c b m)))))
.

Definition CapacityLaw : Prop :=
allN (fun n => allN (fun u => allN (fun k => allMap (fun p =>
  iffP (Available n u k p) (price n u k p)))))
.

Definition PaceLaw : Prop :=
allN (fun n => allN (fun u => allN (fun k => allMap (fun p =>
  iffP (Paced n u k p) (price n u k p)))))
.

Definition MeterLaw : Prop :=
allN (fun u => allMap (fun p => allN (fun t => allN (fun j =>
  implies (ltN j u)
    (eqN (load (tickets u p) t j) (divide (plusN (bill t p) j) u))))))
.

Definition RealizationLaw : Prop :=
onCounts (fun c => allN (fun b => eventually (fun m =>
  both (Split c b m) (Paced (span m) (width c b) (columns b) (moved c b m)))))
.

Definition CostLaw : Prop :=
allN (fun n => allN (fun u => allN (fun k => allMap (fun p =>
  allTable (fun a => allTable (fun b => implies (clash n u k p a b)
    (both (leN 2 u) (both (leN 2 k) (ltN u (bill n p))))))))))
.

Definition FirstLaw : Prop :=
allN (fun u => allN (fun k => implies (leN 2 u) (implies (leN 2 k)
  (clash (nextN u) u k (fun _ => 1) (play noB u) (play yesB u)))))
.

Definition NameLaw : Prop :=
allN (fun n => allN (fun u => allN (fun k => allMap (fun p =>
  allTable (fun a => allTable (fun b => implies (clash n u k p a b)
    (negP (someMap (fun f => Carries n u a b f)))))))))
.

Definition HistoryLaw : Prop :=
allN (fun n => allN (fun u => allTable (fun a => allTable (fun b =>
  implies (allN (fun t => implies (leN t n) (EndMatch t u a b)))
    (allN (fun i => allN (fun j => implies (ltN i n)
      (implies (ltN j u) (eqN (a i j) (b i j))))))))))
.

Theorem original_law : OriginalLaw.
Proof. exact original. Qed.

Theorem capacity_law : CapacityLaw.
Proof.
  intros n u k p. split.
  - intros [a h]. exact (lower n u k p a h).
  - intro h. exists (tickets u p). exact (upper n u k p h).
Qed.

Theorem pace_law : PaceLaw.
Proof.
  intros n u k p. split.
  - intros [h _]. exact (lower n u k p _ h).
  - intro h. exact (conj (upper n u k p h) (balanced n u p)).
Qed.

Theorem meter_law : MeterLaw.
Proof. exact load_rule. Qed.

Theorem realization_law : RealizationLaw.
Proof.
  intros c info b. destruct (original_law c info b) as [base source].
  exists base. intros m late. destruct (source m late) as [trace pr].
  exact (conj trace (proj2 (pace_law _ _ _ _) pr)).
Qed.

Theorem cost_law : CostLaw.
Proof. exact floor_of_clash. Qed.

Theorem first_law : FirstLaw.
Proof. exact first_clash. Qed.

Theorem name_law : NameLaw.
Proof.
  intros n u k p a b [_ [_ [_ [_ [_ data]]]]] [f renamed].
  destruct data as [i [j [lt [last [[x [hx [one two]]] miss]]]]].
  destruct (renamed x hx) as [small same].
  apply miss. exists (f x). split; [exact small|].
  unfold eqN,ltN,implies in same.
  rewrite <- !same by lia. exact (conj one two).
Qed.

Theorem history_law : HistoryLaw.
Proof.
  unfold HistoryLaw, allN, allTable, EndMatch, implies, eqN, ltN, leN.
  intros n u a b same i j hi hj.
  pose proof (same i ltac:(lia) j hj) as first.
  pose proof (same (S i) hi j hj) as second.
  unfold load in *. cbn [bill] in second; lia.
Qed.

From Stdlib Require Import Arith Lia.
Require LastSignal AlarmTags.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition someMap (f : (nat -> nat) -> Prop) := exists p, f p.
Definition plusN (a b : nat) := a+b.
Definition minusN (a b : nat) := a-b.
Definition timesN (a b : nat) := a*b.
Definition bell := LastSignal.bell.
Definition quo (a b:nat) := a/b.
Definition remN (a b:nat) := a mod b.
Definition smaller := Nat.min.
Definition issue (n x a:nat) := if x<=?n then S a else 0.

Definition LastAt : nat -> nat -> Prop :=
fun k n => both (bell n k) (allN (fun j => implies (bell j k) (leN j n)))
.

Definition After : nat -> nat -> nat -> Prop :=
fun k n w => someN (fun j => both (leN (plusN n w) j) (bell j k))
.

Definition RoundUp : nat -> nat -> nat :=
fun d h => quo (minusN (plusN h d) 1) d
.

Definition Price : nat -> nat -> nat -> nat :=
fun n d h => plusN 2 (smaller (quo n d) (RoundUp d h))
.

Definition Ticket : nat -> nat -> nat -> nat -> nat :=
fun n d h x => issue n x (smaller (quo (minusN n x) d) (RoundUp d h))
.

Definition Answer : nat -> nat -> nat -> nat -> nat -> Prop :=
fun n d r a w => both (ltN 0 a)
  (leN w (plusN (timesN d (minusN a 1)) (remN (minusN (plusN n d) r) d)))
.

Definition Fits : nat -> nat -> nat -> nat -> (nat -> nat) -> Prop :=
fun k d h s g => both (allN (fun x => ltN (g x) s))
  (allN (fun x => allN (fun y => implies (eqN (remN x d) (remN y d))
    (implies (eqN (g x) (g y)) (allN (fun w => implies (leN w h)
       (iffP (After k x w) (After k y w))))))))
.

Definition Enough : nat -> nat -> nat -> nat -> Prop :=
fun k d h s => someMap (fun g => Fits k d h s g)
.

Definition LastLaw : Prop :=
allN (fun k => iffP (someN (fun n => LastAt k n)) (leN 2 k))
.

Definition EndsLaw : Prop :=
both (LastAt 2 90) (LastAt 3 23)
.

Definition ReadyLaw : Prop :=
allN (fun k => allN (fun n => implies (LastAt k n)
  (allN (fun x => allN (fun w => iffP (After k x w) (leN (plusN x w) n))))))
.

Definition PriceLaw : Prop :=
allN (fun k => allN (fun n => allN (fun d => allN (fun h => allN (fun s =>
  implies (LastAt k n) (implies (ltN 0 d)
    (iffP (Enough k d h s) (leN (Price n d h) s))))))))
.

Definition TicketLaw : Prop :=
allN (fun k => allN (fun n => allN (fun d => allN (fun h =>
  implies (LastAt k n) (implies (ltN 0 d)
    (both (Fits k d h (Price n d h) (Ticket n d h))
      (allN (fun x => allN (fun w => implies (leN w h)
         (iffP (Answer n d (remN x d) (Ticket n d h x) w) (After k x w)))))))))))
.

Definition FullLaw : Prop :=
allN (fun n => allN (fun d => allN (fun h => implies (ltN 0 d)
  (iffP (eqN (Price n d h) (plusN 2 (quo n d)))
     (either (eqN (quo n d) 0) (ltN (timesN (minusN (quo n d) 1) d) h))))))
.

Definition EndlessLaw : Prop :=
allN (fun k => allN (fun d => allN (fun h => allN (fun s =>
  implies (leN k 1) (iffP (Enough k d h s) (ltN 0 s))))))
.

Theorem last_law : LastLaw.
Proof. exact LastSignal.last_iff. Qed.

Theorem ends_law : EndsLaw.
Proof. exact (conj LastSignal.last_two LastSignal.last_three). Qed.

Theorem ready_law : ReadyLaw.
Proof. intros k n L x w. exact (AlarmTags.deadline _ _ _ _ L). Qed.

Theorem price_law : PriceLaw.
Proof. exact AlarmTags.exact_price. Qed.

Theorem ticket_law : TicketLaw.
Proof.
  intros k n d h L P;split.
  - exact (AlarmTags.ticket_ok k n d h _ L P (le_n _)).
  - intros x w W. exact (AlarmTags.decode k n d h x w L P W).
Qed.

Theorem full_law : FullLaw.
Proof.
  intros n d h P.
  unfold iffP,eqN,ltN,either,Price,RoundUp,plusN,quo,smaller,timesN,minusN in *.
  fold (AlarmTags.ceiling d h).
  destruct (Nat.eq_dec (n/d) 0) as [Q|Q];[lia|].
  split.
  - intro E;right.
    apply AlarmTags.ceil_lower;lia.
  - intros [Z|Z];[lia|]. pose proof (AlarmTags.ceil_upper d h P).
    assert (J:n/d<=AlarmTags.ceiling d h) by nia. lia.
Qed.

Theorem endless_law : EndlessLaw.
Proof. exact AlarmTags.always. Qed.

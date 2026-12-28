From Stdlib Require Import Arith Lia List.
Require Import Persistent WidthCounts.

Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition plusN (a b : nat) := a+b.
Definition matchTotal m l d n := collection (2*m) l d n (2*m-2).
Definition rawTotal m l d n := positions (2*m) l d n (2*m-2).
Definition faithful m l d n := honest (2*m) l d n (2*m-2).

Definition Listed : nat -> Prop :=
fun m => either (eqN m 7) (eqN m 23)
.

Definition ReturnAfter : nat -> nat -> Prop :=
fun m q => allN (fun l => allN (fun d => allN (fun n =>
  iffP (faithful m l d n) (both (matchTotal m l d n) (matchTotal m l (plusN d q) n)))))
.

Definition TranslationLaw : Prop :=
allN (fun m => allN (fun l => allN (fun d => allN (fun n => implies (Listed m)
  (iffP (matchTotal m l d n) (rawTotal m l d n))))))
.

Definition FourteenLaw : Prop :=
allN (fun l => allN (fun d => allN (fun n =>
  iffP (matchTotal 7 l d n) (either (faithful 7 l d n)
    (both (eqN l 4) (both (leN 3 d) (leN d 11)))))))
.

Definition FortySixLaw : Prop :=
allN (fun l => allN (fun d => allN (fun n =>
  iffP (matchTotal 23 l d n) (either (faithful 23 l d n)
    (either (both (eqN l 6) (eqN d 5))
            (both (eqN l 7) (either (eqN d 9) (eqN d 10))))))))
.

Definition PersistenceLaw : Prop :=
allN (fun m => allN (fun l => allN (fun d => allN (fun n =>
  implies (Listed m) (iffP (faithful m l d n)
    (allN (fun j => matchTotal m l (plusN d j) n)))))))
.

Definition PriceLaw : Prop :=
allN (fun q => both (iffP (ReturnAfter 7 q) (leN 9 q))
                    (iffP (ReturnAfter 23 q) (leN 2 q)))
.

Theorem translation_law : TranslationLaw.
Proof.
  intros m l d n X. unfold Listed,either,eqN in X.
  destruct X as [->| ->].
  - change (collection 14 l d n 12 <-> positions 14 l d n 12).
    rewrite (bridge _ _ row14),row14. easy.
  - change (collection 46 l d n 44 <-> positions 46 l d n 44).
    rewrite (bridge _ _ row46),row46. easy.
Qed.

Theorem fourteen_law : FourteenLaw.
Proof.
  intros l d n. change (collection 14 l d n 12 <-> honest 14 l d n 12 \/ illusion14 l d).
  rewrite (bridge _ _ row14),(truth _ _ row14). apply cases14.
Qed.

Theorem forty_six_law : FortySixLaw.
Proof.
  intros l d n. change (collection 46 l d n 44 <-> honest 46 l d n 44 \/ illusion46 l d).
  rewrite (bridge _ _ row46),(truth _ _ row46). apply cases46.
Qed.

Theorem persistence_law : PersistenceLaw.
Proof.
  intros m l d n H. exact (no_merge (2*m) l d n (2*m-2)).
Qed.

Theorem price_law : PriceLaw.
Proof. intro q. split;[exact (pay14 q)|exact (pay46 q)]. Qed.

Require Import Triangle.

(* When can the public rule for a legal draw be enforced by pair checks? *)
Definition zeroBit : Bit := false.
Definition someRel (D : Type) (f : Rel D -> Prop) : Prop := exists r, f r.
Definition everyPolicy (D : Type) (f : (D -> D -> D -> Prop) -> Prop) : Prop := forall r, f r.

Definition DefinedByPairs : forall D : Type, (D -> D -> D -> Prop) -> Prop :=
fun D legal =>
  someRel D (fun p => someRel D (fun q => someRel D (fun r =>
    everyD D (fun a => everyD D (fun b => everyD D (fun c =>
      iffP (legal a b c) (both (p a b) (both (q b c) (r c a)))))))))
.

Definition Mix : forall D : Type, (D -> D -> D -> Prop) -> Prop :=
fun D legal =>
  everyD D (fun a => everyD D (fun b => everyD D (fun c =>
    everyD D (fun x => everyD D (fun y => everyD D (fun z =>
      implies (legal a b z) (implies (legal x b c)
        (implies (legal a y c) (legal a b c)))))))))
.

Definition PolicyLaw : Prop :=
everyType (fun D => everyPolicy D (fun legal =>
  iffP (DefinedByPairs D legal) (Mix D legal)))
.

Definition EvenPolicy : Bit -> Bit -> Bit -> Prop :=
fun a b c => eqD Bit (addBit a b) c
.

Definition HiddenLaw : Prop :=
both (EvenPolicy zeroBit zeroBit zeroBit)
  (both (EvenPolicy oneBit zeroBit oneBit)
  (both (EvenPolicy zeroBit oneBit oneBit)
  (both (denied (EvenPolicy zeroBit zeroBit oneBit))
        (denied (DefinedByPairs Bit EvenPolicy)))))
.

Theorem policy_law : PolicyLaw.
Proof.
  intros D legal. split.
  - intros [p [q [r def]]] a b c x y z ab bc ca.
    apply (proj2 (def a b c)). split.
    + exact (proj1 (proj1 (def a b z) ab)).
    + split.
      * exact (proj1 (proj2 (proj1 (def x b c) bc))).
      * exact (proj2 (proj2 (proj1 (def a y c) ca))).
  - intros m.
    exists (fun a b => exists z, legal a b z),
           (fun b c => exists x, legal x b c),
           (fun c a => exists y, legal a y c).
    intros a b c. split.
    + intros h. split. now exists c. split. now exists a. now exists b.
    + intros [[z az] [[x xb] [y yc]]]. exact (m a b c x y z az xb yc).
Qed.

(* Three separate witnesses for the pairs of 001. *)
Theorem hidden_law : HiddenLaw.
Proof.
  assert (no : ~ EvenPolicy zeroBit zeroBit oneBit).
  { unfold EvenPolicy, eqD. discriminate. }
  split. reflexivity. split. reflexivity. split. reflexivity. split. exact no.
  intro h. apply no.
  apply (proj1 (policy_law Bit EvenPolicy) h false false true true true false); reflexivity.
Qed.

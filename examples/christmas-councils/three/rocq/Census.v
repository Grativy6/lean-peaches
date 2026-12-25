(* A census of all binary reports, including the empty table. Each of
   the twelve cells is selected independently, once false and once true. *)
Require Import Triangle.

Definition Table := bool -> bool -> bool.
Definition readTable (t : Table) : Rel Bit := fun x y => t x y = true.
Definition any (p : bool -> bool) := orb (p false) (p true).
Definition all (p : bool -> bool) := andb (p false) (p true).
Definition eqBit (x y : bool) := negb (xorb x y).
Definition agrees (p q : Table) :=
  all (fun b => eqBit (any (fun a => p a b)) (any (fun c => q b c))).
Definition localTest (p q r : Table) :=
  andb (any (fun a => any (p a)))
    (andb (agrees p q) (andb (agrees q r) (agrees r p))).
Definition closes (p q r : Table) (a b c : bool) :=
  andb (p a b) (andb (q b c) (r c a)).
Definition fitsTest (p q r : Table) :=
  any (fun a => any (fun b => any (closes p q r a b))).
Definition carriesTest (p q r : Table) :=
  all (fun a => all (fun b => orb (negb (p a b)) (any (closes p q r a b)))).

(* Reflection, with no dependence on the census results. *)
Definition Says (b : bool) (P : Prop) := b = true <-> P.
Lemma yes_cell b : Says b (b = true).
Proof. split; trivial. Qed.
Lemma yes_both b c P Q : Says b P -> Says c Q -> Says (andb b c) (both P Q).
Proof. unfold Says, both. destruct b,c; intuition discriminate. Qed.
Lemma yes_iff b c P Q : Says b P -> Says c Q -> Says (eqBit b c) (iffP P Q).
Proof. unfold Says, iffP. destruct b,c; cbn; intuition discriminate. Qed.
Lemma yes_imp b c P Q :
  Says b P -> Says c Q -> Says (orb (negb b) c) (implies P Q).
Proof. unfold Says, implies. destruct b,c; cbn; intuition discriminate. Qed.
Lemma yes_all f P : (forall x, Says (f x) (P x)) -> Says (all f) (everyD Bit P).
Proof.
  intros H. unfold all.
  destruct (yes_both _ _ _ _ (H false) (H true)) as [fw bw].
  split. intros e x. destruct (fw e). destruct x; assumption.
  intros h. apply bw. split; apply h.
Qed.
Lemma yes_any f P : (forall x, Says (f x) (P x)) -> Says (any f) (someD Bit P).
Proof.
  intros H. split.
  - unfold any. destruct (f false) eqn:zero.
    + intros _. exists false. apply (proj1 (H false)). exact zero.
    + intros one. exists true. apply (proj1 (H true)). exact one.
  - intros [x px]. unfold any. apply (proj2 (H x)) in px.
    destruct x; rewrite px; destruct (f false); reflexivity.
Qed.

Lemma agrees_spec p q : Says (agrees p q) (MatchAt Bit (readTable p) (readTable q)).
Proof. apply yes_all. intro b. apply yes_iff; apply yes_any; intro; apply yes_cell. Qed.

Theorem local_spec p q r :
  Says (localTest p q r) (Local Bit (readTable p) (readTable q) (readTable r)).
Proof.
  apply yes_both.
  - apply yes_any. intro. apply yes_any. intro. apply yes_cell.
  - apply yes_both. apply agrees_spec. apply yes_both; apply agrees_spec.
Qed.

Lemma closes_spec p q r a b c :
  Says (closes p q r a b c)
    (both (readTable p a b) (both (readTable q b c) (readTable r c a))).
Proof. apply yes_both. apply yes_cell. apply yes_both; apply yes_cell. Qed.

Theorem fits_spec p q r :
  Says (fitsTest p q r) (Fits Bit (readTable p) (readTable q) (readTable r)).
Proof. apply yes_any. intro. apply yes_any. intro. apply yes_any. intro. apply closes_spec. Qed.

Theorem carries_spec p q r :
  Says (carriesTest p q r) (Carries Bit (readTable p) (readTable q) (readTable r)).
Proof.
  apply yes_all. intro. apply yes_all. intro. apply yes_imp.
  apply yes_cell. apply yes_any. intro. apply closes_spec.
Qed.

Definition table (ff ft tf tt : bool) : Table :=
  fun x y => if x then (if y then tt else tf) else (if y then ft else ff).
Theorem table_complete (t : Table) x y :
  table (t false false) (t false true) (t true false) (t true true) x y = t x y.
Proof. destruct x,y; reflexivity. Qed.
Theorem table_unique (a b c d i j k l : bool) :
  (forall x y, table a b c d x y = table i j k l x y) ->
  a = i /\ b = j /\ c = k /\ d = l.
Proof.
  intro H. split. exact (H false false). split. exact (H false true).
  split. exact (H true false). exact (H true true).
Qed.

Definition sumBit (f : bool -> nat) := f false + f true.
Definition sumTables (f : Table -> nat) :=
  sumBit (fun a => sumBit (fun b => sumBit (fun c => sumBit (fun d =>
    f (table a b c d))))).
Definition count (test : Table -> Table -> Table -> bool) :=
  sumTables (fun p => sumTables (fun q => sumTables (fun r =>
    if test p q r then 1 else 0))).
Definition blocked p q r := andb (localTest p q r) (negb (fitsTest p q r)).
Definition retained p q r :=
  andb (localTest p q r)
    (andb (carriesTest p q r) (andb (carriesTest q r p) (carriesTest r p q))).

Theorem census :
  count (fun _ _ _ => true) = 4096 /\
  count localTest = 405 /\ count blocked = 4 /\ count retained = 165.
Proof. vm_compute. repeat split. Qed.

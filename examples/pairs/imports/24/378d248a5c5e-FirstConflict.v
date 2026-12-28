From Stdlib Require Import Arith List Lia Bool.
Require Import Readers Neighbour VisibleRows Names SevenRoles Realize BuildPair.
Import ListNotations.

Definition opened := wire true false true false false true true false.
Definition level i := match i with Eye=>0 | Arm|Side|Bend=>1 | Join=>2 | _=>3 end.
Definition back i := match i with End1|End2=>Join|Join=>Arm|_=>Eye end.
Lemma bound_7 (p:pattern) m : p=closed /\ m=2 \/ p=opened /\ m=1 ->
     fits Seven (line p) m.
Proof.
  intros [[-> ->]|[-> ->]];split;[intros [];reflexivity| |intros [];reflexivity|].
  all: split;[intros [] [];reflexivity|].
  all: split;[intros [];vm_compute;lia|exists End1;vm_compute;easy].
Qed.
Lemma view_7 (p:pattern) : p=closed \/ p=opened -> sight Seven (line p) Eye level.
Proof.
  intros [->| ->];split;try reflexivity.
  all: split;[intros [] [];cbn;try discriminate;lia|].
  all: intros v N;exists (back v);destruct v;try contradiction;(split;[reflexivity|cbn;lia]).
Qed.
Theorem at_seven L : length (names L)=7 -> active_pair L.
Proof.
  intro E.
  assert (U:forall i j,level i<=2 -> line opened i j=line closed i j).
  { intros [] [];cbn;try reflexivity;lia. }
  assert (T:test Seven (neighbours Seven (line opened)) Eye 1<>
        test Seven (neighbours Seven (line closed)) Eye 2) by (vm_compute;discriminate).
  destruct (pair Seven L _ _ _ _ _ _ (eq_sym E) ltac:(lia)
     (bound_7 opened 1 ltac:(tauto)) (bound_7 closed 2 ltac:(tauto))
     (view_7 opened ltac:(tauto)) (view_7 closed ltac:(tauto)) U T)
     as [f [g [h [_ [_ C]]]]].
  exists g,h;exact C.
Qed.

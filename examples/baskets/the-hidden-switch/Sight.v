From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Columns Omissions Edges Bill Frontier Direct.
Require Import Switch TwoStates ThirtyOne.
Definition ifBit (b x y:bool) := if b then x else y.
Definition eightySix:=86.
Definition onEvery:Seen:=fun _=>true.

Definition ProbeMask : Seen -> Seen -> nat -> bool -> bool :=
fun x y i b => ifBit b (y i) (x i)
.

Definition SameOn : nat -> Seen -> Seen -> Table -> Table -> Prop :=
fun n x y f g => allN (fun i => allB (fun b =>
  implies (ltN i n) (implies (eqB (ProbeMask x y i b) lit) (eqN (f i b) (g i b)))))
.

Definition Full : nat -> Seen -> Seen -> Prop :=
fun n x y => allN (fun i => implies (ltN i n) (both (eqB (x i) lit) (eqB (y i) lit)))
.


Definition usable {T:Type} (P Q:list T->Prop) m (label:bool) f :=
  if label then aware P Q m f else common P Q m f.
Definition decides {T:Type} (P Q:list T->Prop) m slots label x y :=
  forall f g,Within (S m) slots f->Within (S m) slots g->SameOn (S m) x y f g->
    usable P Q m label f->usable P Q m label g.
Definition budgeted {T:Type} (P Q:list T->Prop) m slots label cost :=
  exists x y,decides P Q m slots label x y /\ count (S m) x+count (S m) y<=cost.
Definition SeenLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allB (fun label => allSeen (fun x => allSeen (fun y =>
   implies (leN (plusC a b) m)
     (iffP (decides P Q m (Spaces m a b) label x y) (Full (successor m) x y)))))))
.

Definition BudgetLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allB (fun label => allN (fun cost =>
  implies (leN (plusC a b) m)
    (iffP (budgeted P Q m (Spaces m a b) label cost)
      (leN (plusC (successor m) (successor m)) cost))))))
.

Definition DirectLaw : Prop :=
allB (fun label => allN (fun cost =>
   iffP (budgeted reserve reserve fortyTwo fourteen label cost) (leN eightySix cost)))
.

Definition MissingLaw : Prop :=
allB (fun label => deny (decides reserve reserve fortyTwo fourteen label onEvery empty))
.

Lemma specialize_mode {T:Type} {P Q:list T->Prop} {m label f}
    (h:usable P Q m label f) b : knows P Q m (fixedMode b f).
Proof.
  destruct label. exact (h b).
  destruct h as [fn r]. exists fn. intros xs l i top. exact (r xs l i top b).
Qed.

Lemma one_mode {T:Type} {P Q:list T->Prop} {m slots x y label}
    (h:decides P Q m slots label x y) b:
    Direct.readsEnough P Q m slots (fun i=>ProbeMask x y i b).
Proof.
  intros good other fits fitOther eq valid.
  pose (f:=(fun i _=>good i):Table).
  pose (g:=(fun i t=>if Bool.bool_dec t b then other i else good i):Table).
  assert (orig:usable P Q m label f).
  { destruct label.
    - intro. exact valid.
    - destruct valid as [read ok]. exists read. intros xs l i top any. exact (ok xs l i top). }
  assert (gfit:Within (S m) slots g).
  { intros i l t. unfold g. change (i<S m)in l. destruct (Bool.bool_dec t b).
    - apply fitOther. unfold ltN. lia.
    - apply fits. unfold ltN. lia. }
  assert (agrees:SameOn (S m) x y f g).
  { intros i t l vis. unfold eqN,f,g. destruct (Bool.bool_dec t b).
    - subst t. apply eq. change(i<S m)in l. lia. exact vis.
    - reflexivity. }
  assert (ffit:Within (S m) slots f).
  { intros i l t. apply fits. unfold ltN in *. lia. }
  pose proof (h f g ffit gfit agrees orig)as test.
  pose proof (specialize_mode test b)as ans.
  unfold fixedMode,g in ans. destruct (Bool.bool_dec b b);[exact ans|contradiction].
Qed.

Theorem seen_law : SeenLaw.
Proof.
  intros T P Q a b p u m label x y room. split.
  - intros h i l. change (i<S m)in l.
    assert (use:forall s,ProbeMask x y i s=true).
    { intro s. exact (proj1 (Direct.visible_law _ _ _ _ _ p u m _ room) (one_mode h s)
        i ltac:(unfold leN;lia)). }
    exact (conj (use false) (use true)).
  - intros full f g _ _ eq valid.
    assert (same:forall i,i<=m->forall b,f i b=g i b).
    { intros i lim state. assert (t:i<S m)by lia.
      destruct (full i t)as [v w]. destruct state. exact (eq i true t w). exact (eq i false t v). }
    destruct label.
    + intro state. destruct (specialize_mode valid state)as [read ok].
      exists read. intros xs len i top. unfold fixedMode. rewrite <-(same i top state). exact (ok xs len i top).
    + destruct valid as [read ok]. exists read. intros xs len i top state.
      rewrite <-(same i top state). exact (ok xs len i top state).
Qed.

Theorem budget_law : BudgetLaw.
Proof.
  intros T P Q a b p u m label cost room.
  change(budgeted P Q m (Spaces m a b) label cost<->S m+S m<=cost). split.
  - intros [x [y [h cap]]].
    pose proof (proj1 (seen_law _ _ _ _ _ p u m label x y room) h)as bothOK.
    rewrite (Direct.full_count (S m) x (fun i l=>proj1 (bothOK i l))),
       (Direct.full_count (S m) y (fun i l=>proj2 (bothOK i l))) in cap. exact cap.
  - intro fee. exists onEvery,onEvery. split.
    + apply (proj2 (seen_law _ _ _ _ _ p u m label _ _ room)). intros i _. split;reflexivity.
    + now rewrite (Direct.full_count (S m) onEvery (fun _ _=>eq_refl)).
Qed.
Theorem direct_law : DirectLaw.
Proof. intros l c. exact (budget_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42 l c ltac:(change(15+15<=42);lia)). Qed.
Theorem missing_law : MissingLaw.
Proof.
  intros label h.
  pose proof (proj1 (seen_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42 label onEvery empty
    ltac:(change(15+15<=42);lia)) h)as bothOK.
  assert (failed:false=true) by exact(proj2 (bothOK 0 (Nat.lt_0_succ _))).
  discriminate.
Qed.

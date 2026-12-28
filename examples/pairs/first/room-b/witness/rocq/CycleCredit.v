From Stdlib Require Import List Lia Classical_Prop.

Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allTypes (f : Type -> Prop) := forall T : Type, f T.
Definition allAt (T : Type) (f : T -> Prop) := forall x, f x.
Definition someAt (T : Type) (f : T -> Prop) := exists x, f x.
Definition sameAt (T : Type) (x y : T) := x = y.
Definition allLists (T : Type) (f : list T -> Prop) := forall xs, f xs.
Definition inList (T : Type) (x : T) (xs : list T) := In x xs.
Definition family (T : Type) (f : (T -> Prop) -> Prop) := forall q, f q.
Definition anyFamily (T : Type) (f : (T -> Prop) -> Prop) := exists q, f q.
Definition allEdges (T : Type) (f : (T -> T -> Prop) -> Prop) := forall e, f e.
Inductive credit (T : Type) (e : T -> T -> Prop) (s : T -> Prop) : T -> Prop :=
  | start : forall x, s x -> credit T e s x
  | relay : forall x y, credit T e s x -> e x y -> credit T e s y.

Definition Walk : forall T : Type, (T -> T -> Prop) -> T -> T -> Prop :=
fun T e x y => credit T e (fun z => sameAt T z x) y
.

Definition Cycle : forall T : Type, (T -> T -> Prop) -> T -> Prop :=
fun T e x => someAt T (fun y => both (e y x) (Walk T e x y))
.

Definition FitsDesk : forall T : Type, (T -> T -> Prop) -> (T -> Prop) -> (T -> Prop) -> Prop :=
fun T e seed q => allAt T (fun x => iffP (q x)
  (either (seed x) (someAt T (fun y => both (e y x) (q y)))))
.

Definition RootLaw : Prop :=
allTypes (fun T => allEdges T (fun e => family T (fun s =>
  FitsDesk T e s (credit T e s))))
.

Definition TraceLaw : Prop :=
allTypes (fun T => allEdges T (fun e => family T (fun s => allAt T (fun x =>
  iffP (credit T e s x) (someAt T (fun y => both (s y) (Walk T e y x)))))))
.

Definition ForcedLaw : Prop :=
allTypes (fun T => allEdges T (fun e => family T (fun s => allAt T (fun x =>
  iffP (family T (fun q => implies (FitsDesk T e s q) (q x))) (credit T e s x)))))
.

Definition PhantomLaw : Prop :=
allTypes (fun T => allEdges T (fun e => family T (fun s => allAt T (fun x =>
  allLists T (fun desks => implies (allAt T (fun z => inList T z desks))
    (iffP (both (anyFamily T (fun q => both (FitsDesk T e s q) (q x))) (negP (credit T e s x)))
          (both (someAt T (fun a => both (Cycle T e a) (Walk T e a x))) (negP (credit T e s x)))))))))
.

Lemma stay (T : Type) (e : T -> T -> Prop) (x : T) : Walk T e x x.
Proof. apply start. reflexivity. Qed.

Lemma extend (T : Type) (e : T -> T -> Prop) (s : T -> Prop) (x y : T) :
  credit T e s x -> Walk T e x y -> credit T e s y.
Proof.
  intros atx steps. induction steps as [z eq | u v old ih edge].
  - unfold sameAt in eq. now subst z.
  - eapply relay; eauto.
Qed.

Theorem root_law : RootLaw.
Proof.
  intros T e s x. split.
  - intro h. inversion h as [z seed|u v old edge]; subst.
    + now left.
    + right. exists u. now split.
  - intros [seed|[a [edge ok]]].
    + now apply start.
    + eapply relay; eauto.
Qed.

Theorem trace_law : TraceLaw.
Proof.
  intros T e s x. split.
  - intro h. induction h as [x seed|u v old [z [p q]] edge].
    + exists x. split; [exact seed|apply stay].
    + exists z. split; [exact p|]. unfold Walk in *. eapply relay; eauto.
  - intros [y [seed run]]. eapply extend; [apply start;exact seed|exact run].
Qed.

Theorem forced_law : ForcedLaw.
Proof.
  intros T e s x. split.
  - intro h. exact (h _ (root_law T e s)).
  - intros proof q table. induction proof as [u seed|u v old ih edge].
    + apply (proj2 (table u)). now left.
    + apply (proj2 (table v)). right. exists u. now split.
Qed.

Lemma supports (T : Type) (e : T -> T -> Prop) (s : T -> Prop) (a : T)
  (loop : Cycle T e a) : FitsDesk T e s (fun z => credit T e s z \/ Walk T e a z).
Proof.
  intro z. split.
  - intros [seeded|path].
    + destruct (proj1 (root_law T e s z) seeded) as [h|[y [arc old]]].
      * now left.
      * right. exists y. split; [exact arc|now left].
    + destruct (proj1 (root_law T e (fun u => u=a) z) path) as [eq|[y [arc old]]].
      * subst z. destruct loop as [y [edge walk]]. right. exists y.
        split; [exact edge|now right].
      * right. exists y. split; [exact arc|now right].
  - intros [seed|[y [arc [old|path]]]].
    + left. now apply start.
    + left. eapply relay; eauto.
    + right. unfold Walk in *. eapply relay; eauto.
Qed.

Lemma upstream (T : Type) (e : T -> T -> Prop) (s : T -> Prop)
  (prev : forall x, s x -> exists y, e y x /\ s y) (n : nat) :
    forall x, s x -> (exists a, Cycle T e a /\ Walk T e a x) \/
      exists l : list T, NoDup l /\ length l=n /\ forall y, In y l -> Walk T e y x.
Proof.
  induction n as [|n ih]; intros x hx.
  - right. exists nil. split; [constructor|]. split; [reflexivity|intros y h;inversion h].
  - destruct (prev x hx) as [y [edge sy]].
    destruct (ih y sy) as [[a [cycle walk]]|[l [d [size path]]]].
    + left. exists a. split; [exact cycle|]. unfold Walk in *. eapply relay; eauto.
    + destruct (classic (In x l)) as [back|fresh].
      * left. exists x. split; [exists y;split;[exact edge|now apply path]|apply stay].
      * right. exists (x::l). split; [now constructor|]. split; [simpl;lia|].
        intros u [eq|old].
        -- subst u. apply stay.
        -- unfold Walk. eapply relay; [apply path; exact old|exact edge].
Qed.

Theorem phantom_law : PhantomLaw.
Proof.
  intros T e s x desks all. split.
  - intros [[q [table atx]] missing]. split; [|exact missing].
    set (u := fun z => q z /\ ~credit T e s z).
    assert (prev : forall z, u z -> exists a, e a z /\ u a).
    { intros z [yes bad]. destruct (proj1 (table z) yes) as [seed|[a [edge back]]].
      - exfalso. apply bad. now apply start.
      - exists a. split; [exact edge|]. split; [exact back|].
        intro h. apply bad. eapply relay; eauto. }
    destruct (upstream T e u prev (S (length desks)) x (conj atx missing))
      as [found|[l [d [size reach]]]].
    + exact found.
    + assert (incl : incl l desks) by (intros z _; exact (all z)).
      pose proof (NoDup_incl_length d incl). lia.
  - intros [[a [cycle path]] missing]. split; [|exact missing].
    exists (fun z => credit T e s z \/ Walk T e a z).
    split; [now apply supports|now right].
Qed.

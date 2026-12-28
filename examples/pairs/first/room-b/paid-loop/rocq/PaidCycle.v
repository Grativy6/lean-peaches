From Stdlib Require Import Arith List Lia Classical_Prop.

Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition plusN (a b : nat) := a+b.
Definition beforeN (a : nat) := Nat.pred a.
Definition zero := 0.
Definition one := 1.
Definition allTypes (f : Type -> Prop) := forall T : Type, f T.
Definition allAt (T : Type) (f : T -> Prop) := forall x, f x.
Definition someAt (T : Type) (f : T -> Prop) := exists x, f x.
Definition sameAt (T : Type) (x y : T) := x = y.
Definition allLists (T : Type) (f : list T -> Prop) := forall xs, f xs.
Definition inList (T : Type) (x : T) (xs : list T) := In x xs.
Definition edgeSets (T : Type) (f : (T -> nat -> T -> Prop) -> Prop) := forall e, f e.
Definition someList (T : Type) (f : list T -> Prop) := exists l, f l.
Definition lengthOf (T : Type) (l : list T) := length l.
Definition noRepeats (T : Type) (l : list T) := NoDup l.
Inductive run (T : Type) (e : T -> nat -> T -> Prop) : T -> T -> nat -> Prop :=
  | stop : forall x, run T e x x 0
  | step : forall x y z w c, e x w y -> run T e y z c -> run T e x z (w+c).
Inductive route (T : Type) (e : T -> nat -> T -> Prop) : T -> T -> list T -> Prop :=
  | here : forall x, route T e x x (x::nil)
  | next : forall x y z w l, e x w y -> route T e y z l -> route T e x z (x::l).

Definition Reach : forall T : Type, (T -> nat -> T -> Prop) -> T -> T -> Prop :=
fun T e x y => someN (fun c => run T e x y c)
.

Definition Cover : forall T : Type, (T -> nat -> T -> Prop) -> T -> list T -> Prop :=
fun T e s states => allAt T (fun x => implies (Reach T e s x) (inList T x states))
.

Definition Cap : forall T : Type, (T -> nat -> T -> Prop) -> T -> Prop :=
fun T e s => allAt T (fun x => allN (fun w => allAt T (fun y =>
  implies (Reach T e s x) (implies (e x w y) (leN w one)))))
.

Definition Paid : forall T : Type, (T -> nat -> T -> Prop) -> T -> Prop :=
fun T e s => someAt T (fun x => someAt T (fun y => someN (fun w =>
  both (Reach T e s x) (both (e x w y) (both (ltN zero w) (Reach T e y x))))))
.

Definition Cycle : forall T : Type, (T -> nat -> T -> Prop) -> T -> Prop :=
fun T e s => someAt T (fun x => someAt T (fun y => someN (fun w => someList T (fun l =>
  both (Reach T e s x) (both (e x w y) (both (ltN zero w)
    (both (route T e y x l) (noRepeats T l))))))))
.

Definition CycleLaw : Prop :=
allTypes (fun T => edgeSets T (fun e => allAt T (fun s =>
  iffP (Paid T e s) (Cycle T e s))))
.

Definition PumpLaw : Prop :=
allTypes (fun T => edgeSets T (fun e => allAt T (fun s =>
  implies (Paid T e s) (allN (fun b => someAt T (fun y => someN (fun c =>
    both (run T e s y c) (ltN b c))))))))
.

Definition ExactLaw : Prop :=
allTypes (fun T => edgeSets T (fun e => allAt T (fun s => allLists T (fun states =>
  implies (Cover T e s states) (implies (Cap T e s)
    (iffP (Cycle T e s) (someAt T (fun y => run T e s y (lengthOf T states)))))))))
.

Section Proofs.
Context {T : Type} {e : T -> nat -> T -> Prop}.

Lemma prepend x y z w : e x w y -> Reach T e y z -> Reach T e x z.
Proof. intros arc [c r]. exists (w+c). eapply step; eauto. Qed.

Lemma concat x y z c d :
  run T e x y c -> run T e y z d -> run T e x z (c+d).
Proof.
  intros r tail. induction r as [x|x t u w k edge rest ih].
  - exact tail.
  - rewrite <- Nat.add_assoc. eapply step; eauto.
Qed.

Lemma route_run x y vs : route T e x y vs -> Reach T e x y.
Proof.
  intro path. induction path.
  - exists 0. apply stop.
  - eapply prepend; eauto.
Qed.

Lemma suffix x y z vs : route T e x y vs -> NoDup vs -> In z vs ->
  exists tail, route T e z y tail /\ NoDup tail.
Proof.
  intros path. induction path as [u|u v t w l edge rest ih]; intros nodup mem.
  - destruct mem as [eq|bad]; [subst;exists (z::nil);split;[apply here|exact nodup]|contradiction].
  - destruct mem as [eq|inl].
    + subst. exists (z::l). split; [eapply next;eauto|exact nodup].
    + apply ih; [now inversion nodup|exact inl].
Qed.

Lemma simple x y : Reach T e x y -> exists l, route T e x y l /\ NoDup l.
Proof.
  intros [c runxy]. induction runxy as [u|u v t w k edge rest [l [route0 clean]]].
  - exists (u::nil). split; [apply here|]. constructor; [simpl;tauto|constructor].
  - destruct (classic (In u l)) as [back|fresh].
    + eapply suffix; eauto.
    + exists (u::l). split; [eapply next;eauto|now constructor].
Qed.

Lemma reach_here x : Reach T e x x.
Proof. exists 0. apply stop. Qed.

Lemma tail_cap x w y : Cap T e x -> e x w y -> Cap T e y.
Proof.
  intros h edge u k v walk. apply h. eapply prepend; eauto.
Qed.

Lemma many s y c : run T e s y c -> Cap T e s ->
  Paid T e s \/ exists l, NoDup l /\ length l=S c /\ forall x, In x l -> Reach T e s x.
Proof.
  intro p. induction p as [x|x u y w k edge tail ih]; intro cap.
  - right. exists (x::nil). split; [constructor;[simpl;tauto|constructor]|].
    split; [reflexivity|]. intros v [eq|bad]; [subst;apply reach_here|contradiction].
  - destruct (ih (tail_cap _ _ _ cap edge)) as [[a [b [t [walk facts]]]]|[l [nd [size via]]]].
    + left. exists a,b,t. split; [eapply prepend;eauto|exact facts].
    + assert (inc : forall z, In z l -> Reach T e x z)
        by (intros z mem; eapply prepend; [exact edge|apply via;exact mem]).
      assert (limit : w<=1) by exact (cap x w u (reach_here x) edge).
      destruct w as [|w].
      * right. exists l. now repeat split.
      * destruct (classic (In x l)) as [seen|no].
        -- left. exists x,u,(S w). split; [apply reach_here|].
           split; [exact edge|]. split; [unfold ltN,zero;lia|now apply via].
        -- right. exists (x::l). split; [now constructor|]. split; [simpl;lia|].
           intros v [eq|mem]; [subst;apply reach_here|now apply inc].
Qed.

Lemma loop x c : run T e x x c -> forall n, run T e x x (n*c).
Proof.
  intros path n. induction n; [apply stop|]. rewrite Nat.mul_succ_l. eapply concat; eauto.
Qed.

Lemma prefix_cost x y c : run T e x y c -> Cap T e x ->
  forall d, d<=c -> exists z, run T e x z d.
Proof.
  intro path. induction path as [u|u v t w k edge rest ih]; intros cap d le.
  - replace d with 0 by lia. exists u. apply stop.
  - destruct d as [|d]; [exists u;apply stop|].
    assert (small : w<=1) by exact (cap u w v (reach_here u) edge).
    destruct (ih (tail_cap _ _ _ cap edge) (S d-w) ltac:(lia)) as [z cut].
    exists z. replace (S d) with (w+(S d-w)) by lia. eapply step; eauto.
Qed.
End Proofs.

Theorem cycle_law : CycleLaw.
Proof.
  intros T e s. split.
  - intros [x [y [w [reach [edge [cost back]]]]]].
    destruct (simple _ _ back) as [l [path clean]].
    exists x,y,w,l. split; [exact reach|]. split; [exact edge|].
    split; [exact cost|]. now split.
  - intros [x [y [w [l [reach [edge [cost [route0 _]]]]]]]].
    exists x,y,w. split; [exact reach|]. split; [exact edge|].
    split; [exact cost|]. eapply route_run; eauto.
Qed.

Theorem pump_law : PumpLaw.
Proof.
  intros T e s [x [y [w [[c enter] [edge [positive [d back]]]]]]] b.
  assert (lap : run T e x x (w+d)) by (eapply step;eauto).
  exists x,(c+S b*(w+d)). split.
  - eapply concat; [exact enter|now apply loop].
  - unfold ltN,zero in *. nia.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros T e s states cover cap. split.
  - intro cycle.
    destruct (pump_law T e s (proj2 (cycle_law T e s) cycle) (length states))
      as [y [c [path large]]].
    eapply prefix_cost; [exact path|exact cap|]. unfold ltN,lengthOf in *. lia.
  - intros [y path].
    destruct (many _ _ _ path cap) as [yes|[l [nd [size via]]]].
    + exact (proj1 (cycle_law T e s) yes).
    + assert (sub : incl l states) by (intros z h;exact (cover z (via z h))).
      pose proof (NoDup_incl_length nd sub). unfold lengthOf in *. lia.
Qed.

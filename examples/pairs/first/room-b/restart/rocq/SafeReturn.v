From Stdlib Require Import List Bool.
Import ListNotations.

Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition negP (a : Prop) := ~a.
Definition allAt (X : Type) (p : X -> Prop) := forall x, p x.
Definition same (R : Type) (a b : R) := a = b.
Definition allSteps (p : forall X A R : Type, (X -> A -> X) -> (X -> R) -> Prop) :=
  forall X A R step read, p X A R step read.
Definition allRestores (X R : Type) (p : (R -> X) -> Prop) := forall restore, p restore.
Definition Actions := list.
Definition Plan (A : Type) := list (bool*A).
Definition run (X A : Type) (step:X -> A -> X) (x:X) (xs:list A) := fold_left step xs x.
Definition plain (A:Type) (s:Plan A) := map (@snd bool A) s.
Fixpoint reload (X A R:Type) (step:X -> A -> X) (read:X -> R) (g:R -> X)
 (x:X) (s:Plan A) : X :=
 match s with
 | [] => x
 | (flag,a)::xs => reload X A R step read g (step (if flag then g (read x) else x) a) xs
 end.

Definition Stable : forall X A R : Type, (X -> A -> X) -> (X -> R) -> Prop :=
fun X A R step read => allAt X (fun x => allAt X (fun y =>
  implies (same R (read x) (read y)) (allAt A (fun a =>
    same R (read (step x a)) (read (step y a))))))
.

Definition Sound : forall X R : Type, (X -> R) -> (R -> X) -> Prop :=
fun X R read g => allAt X (fun x => same R (read (g (read x))) (read x))
.

Definition Single : forall X A R : Type, (X -> A -> X) -> (X -> R) -> (R -> X) -> Prop :=
fun X A R step read g => allAt X (fun x => allAt A (fun a =>
  same R (read (step (g (read x)) a)) (read (step x a))))
.

Definition Safe : forall X A R : Type, (X -> A -> X) -> (X -> R) -> (R -> X) -> Prop :=
fun X A R step read g => allAt X (fun x => allAt (Plan A) (fun s =>
  same R (read (reload X A R step read g x s)) (read (run X A step x (plain A s)))))
.

Definition FutureLaw : Prop :=
allSteps (fun X A R step read => iffP (Stable X A R step read)
  (allAt X (fun x => allAt X (fun y => implies (same R (read x) (read y))
   (allAt (Actions A) (fun xs => same R (read (run X A step x xs)) (read (run X A step y xs))))))))
.

Definition RestartLaw : Prop :=
allSteps (fun X A R step read => allRestores X R (fun g => implies (Sound X R read g)
  (iffP (Safe X A R step read g) (Stable X A R step read))))
.

Definition SingleLaw : Prop :=
allSteps (fun X A R step read => allRestores X R (fun g =>
  iffP (Safe X A R step read g) (Single X A R step read g)))
.

Theorem future_law : FutureLaw.
Proof.
  intros X A R f r. split.
  - intros stable x y eq xs. revert x y eq.
    induction xs as [|a rest ih]; intros x y eq.
    + exact eq.
    + apply ih. exact (stable x y eq a).
  - intros all x y eq a. exact (all x y eq [a]).
Qed.

Theorem single_law : SingleLaw.
Proof.
  intros X A R f r g. split.
  - intros all x a. exact (all x [(true,a)]).
  - intro h. assert (stable : Stable X A R f r).
    { intros x y e a. unfold same in *.
      transitivity (r (f (g (r x)) a)); [symmetry; apply h | now rewrite e; apply h]. }
    intros x s. revert x. induction s as [|[flag a] xs ih]; intro x.
    + reflexivity.
    + unfold same, plain, run. cbn [map reload fold_left snd].
      transitivity (r (run X A f (f (if flag then g (r x) else x) a) (plain A xs))).
      * apply ih.
      * apply (proj1 (future_law X A R f r) stable).
        destruct flag; [apply h|reflexivity].
Qed.

Theorem restart_law : RestartLaw.
Proof.
  intros X A R f r g sound. split.
  - intros h x y eq a.
    pose proof (proj1 (single_law X A R f r g) h) as u.
    unfold same in *. transitivity (r (f (g (r x)) a)); [symmetry; apply u | now rewrite eq; apply u].
  - intro st. apply (proj2 (single_law X A R f r g)).
    intros x a. exact (st _ _ (sound x) a).
Qed.

From Stdlib Require Import Arith PeanoNat List Bool Lia.
Require TwoEndorsements.
Import ListNotations.
Open Scope nat_scope.

Inductive entry := root | gap | via (first:nat) (others:list nat).
Definition graph := nat -> entry.
Definition parents e := match e with via a l=>a::l | _=>[] end.
Definition known e := match e with gap=>false | _=>true end.

(* The final name is never charged just for being named. *)
Inductive path (g:graph) : nat -> nat -> list nat -> Prop :=
  | here x : path g x x []
  | hop x y z l : In y (parents (g x)) -> path g y z l -> path g x z (x::l).
Arguments here {g} x.
Arguments hop {g x y z l} _ _.

Definition reaches g x z := exists l,path g x z l.
Definition bounded g x n := forall y l,path g x y l -> length l<n /\ known (g y)=true.
Definition closed g x := exists n,bounded g x n.
Definition meeting g a b := exists x,reaches g a x /\ reaches g b x.
Definition covers g x vs := forall y,reaches g x y -> In y vs.

Lemma append g x y z l r (p:path g x y l) (q:path g y z r) : path g x z (l++r).
Proof.
  induction p as [a|a b c s e _ ih];[exact q|exact (hop e (ih q))].
Qed.

Lemma split_path g x y l (p:path g x y l) z (h:In z l) :
    exists s t,l=s++t /\ path g x z s /\ path g z y t /\ t<>[].
Proof.
  induction p as [a|a b c xs e q ih].
  - contradiction.
  - destruct h as [<-|m].
    + exists [],(a::xs). repeat split;[apply here|exact (hop e q)|discriminate].
    + destruct (ih m) as [s [t [join [left [right ne]]]]].
      exists (a::s),t. split;[now rewrite join|]. split;[exact (hop e left)|auto].
Qed.

Lemma footprint g x y l (p:path g x y l) z (h:In z l) : reaches g x z.
Proof. destruct (split_path _ _ _ _ p _ h) as [s [_ [_ [a _]]]]. now exists s. Qed.

Lemma simple g x y l (p:path g x y l) :
    exists s,path g x y s /\ NoDup s /\ incl s l.
Proof.
  induction p as [a|a b c xs e q ih].
  - exists []. split;[apply here|]. split;[constructor|apply incl_refl].
  - destruct ih as [s [u [nd sub]]].
    destruct (in_dec Nat.eq_dec a s) as [in0|no].
    + destruct (split_path _ _ _ _ u _ in0) as [m [v [join [_ [back _]]]]].
      subst s. exists v. split;[assumption|]. split.
      * apply NoDup_app_remove_l in nd. exact nd.
      * intros z h. right. apply sub;apply in_app_iff;auto.
    + exists (a::s). split;[exact (hop e u)|]. split;[now constructor|].
      intros z [<-|t];[now left|right;apply sub,t].
Qed.

Lemma repeat_path g x l (p:path g x x l) (ne:l<>[]) k :
    exists s,path g x x s /\ k<=length s.
Proof.
  induction k.
  - exists [];split;[apply here|simpl;lia].
  - destruct IHk as [s [q m]]. exists (l++s).
    split;[exact (append _ _ _ _ _ _ p q)|rewrite length_app;destruct l;cbn in *;congruence || lia].
Qed.

Lemma no_loop g x l (h:closed g x) (p:path g x x l) : l=[].
Proof.
  destruct h as [k c]. destruct l;[reflexivity|].
  destruct (repeat_path _ _ _ p ltac:(discriminate) k) as [s [q m]].
  specialize (c _ _ q);lia.
Qed.

Lemma descend g x y (h:closed g x) (e:In y (parents (g x))) : closed g y.
Proof.
  destruct h as [k c]. exists k. intros z s p.
  specialize (c _ _ (hop e p)). cbn in c. split;[lia|tauto].
Qed.

Lemma no_repeats g x y l (p:path g x y l) (h:closed g x) : NoDup l.
Proof.
  induction p as [a|a b c xs e q ih];[constructor|].
  constructor.
  - intro m. destruct (split_path _ _ _ _ q _ m) as [s [_ [_ [u _]]]].
    pose proof (no_loop _ _ _ h (hop e u)). discriminate.
  - apply ih. exact (descend _ _ _ h e).
Qed.

Theorem cap g x vs (v:covers g x vs) (h:closed g x) : bounded g x (length vs+1).
Proof.
  intros y s p. split.
  - assert (sub:incl s vs) by (intros z t;apply v;exact (footprint _ _ _ _ p _ t)).
    pose proof (NoDup_incl_length (no_repeats _ _ _ _ p h) sub);lia.
  - destruct h as [k a]. exact (proj2 (a _ _ p)).
Qed.

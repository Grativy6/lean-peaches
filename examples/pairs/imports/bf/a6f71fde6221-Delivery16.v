(* The visible gap occupies the same position for both accounts.
   The two accounts may put their incorrect answer at different positions. *)
From Stdlib Require Import Arith Bool List Lia.
Require Import CutMenus Covers16.
Import ListNotations.

Fixpoint blanks (s:list (option bool)) :=
  match s with []=>0 | None::t=>S (blanks t) | Some _::t=>blanks t end.
Fixpoint errors (f:nat->bool) (xs:list nat) (s:list (option bool)) :=
  match xs,s with
  | x::q,None::t=>errors f q t
  | x::q,Some b::t=>(if Bool.eqb (f x) b then 0 else 1)+errors f q t
  | _,_=>0
  end.
Definition shared i b j c xs e u v :=
  exists s, length s=length xs /\ blanks s<=e /\ errors (ask i b) xs s<=u /\
    errors (ask j c) xs s<=v.

Lemma needed i b j c xs : forall s,length s=length xs ->
  bill (weight i b j c) xs <= blanks s+errors (ask i b) xs s+errors (ask j c) xs s.
Proof.
  induction xs as [|x q ih]; intros [|[y|] s] h;try discriminate;try (cbn;lia).
  all:specialize (ih s ltac:(cbn [length] in h;lia));
    cbn [bill blanks errors]; unfold weight at 1;
    destruct (ask i b x),(ask j c x);try destruct y;cbn [Bool.eqb];lia.
Qed.

Lemma pay_one i b j c x q e u v : ask i b x=ask j c x ->
  shared i b j c q e u v -> shared i b j c (x::q) e u v.
Proof.
  intros h [s [l [d [r t]]]]. exists (Some (ask i b x)::s).
  cbn [length blanks errors]. rewrite h,Bool.eqb_reflx. lia.
Qed.
Lemma enough i b j c xs : forall e u v,bill (weight i b j c) xs<=e+u+v ->
    shared i b j c xs e u v.
Proof.
  induction xs as [|x q ih]; intros e u v h.
  - exists [];cbn;lia.
  - cbn [bill] in h. unfold weight at 1 in h.
    destruct (Bool.eqb (ask i b x) (ask j c x)) eqn:E.
    + apply pay_one;[exact (proj1 (Bool.eqb_true_iff _ _) E)|apply ih;lia].
    + destruct e as [|e].
      * destruct u as [|u].
        -- destruct (ih 0 0 (v-1) ltac:(lia)) as [s [l [d [r t]]]].
           exists (Some (ask i b x)::s). cbn [length blanks errors].
           rewrite Bool.eqb_reflx. destruct (Bool.eqb (ask j c x) (ask i b x));lia.
        -- destruct (ih 0 u v ltac:(lia)) as [s [l [d [r t]]]].
           exists (Some (ask j c x)::s). cbn [length blanks errors].
           rewrite Bool.eqb_reflx,E. lia.
      * destruct (ih e u v ltac:(lia)) as [s [l [d [r t]]]].
        exists (None::s). cbn [length blanks errors]. lia.
Qed.

Definition decodes xs := forall i b j c,b<48 -> c<48 -> shared i b j c xs 1 1 1 -> i=j.
Theorem threshold xs : decodes xs <-> wins xs.
Proof.
  split.
  - intros ok i b j c ne u v. destruct (le_dec 4 (bill (weight i b j c) xs));[assumption|].
    exfalso. exact (ne (ok i b j c u v (enough i b j c xs 1 1 1 ltac:(lia)))).
  - intros ok i b j c u v [s [l [e [p q]]]].
    pose proof (needed i b j c xs s l).
    assert (d:{i=j}+{i<>j}) by decide equality.
    destruct d as [d|d];[exact d|]. specialize (ok i b j c d u v). lia.
Qed.

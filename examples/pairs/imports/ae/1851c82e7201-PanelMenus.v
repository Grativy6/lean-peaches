From Stdlib Require Import List Arith PeanoNat Bool Lia.
Require Import FirstCatch PrimeWalk.
Import ListNotations.
Require Import PrimeClasses.

(* Ask which surviving pool primes each real test panel demands.
   A budget certificate supplies only the panels needed for the lower bound. *)
Definition family := list (list nat).
Definition panel n ps I :=
  filter (fun p=>forallb (tick n p) I) ps.
Definition menus n ps := map (panel n ps).
Definition acceptable n k ps I :=
  (length I <=? k) && forallb (fun i=>(0 <? i) && (i <? n)) I &&
    negb (length (panel n ps I)=?0).
Definition meets (xs:list nat) (Q:family) :=
   forall m,In m Q -> exists p,In p xs /\ In p m.

Theorem required n k ps f tests S0 (small:n<=820)
    (red:reduction n ps f)
    (check:forallb (acceptable n k ps) tests=true)
    (srv:B.serves n k S0) : meets (map f S0) (menus n ps tests).
Proof.
  pose proof (transferred _ _ _ red _ _ srv) as T.
  destruct red as [ok [inside _]].
  intros y mem;apply in_map_iff in mem. destruct mem as [I [<- h]].
  apply forallb_forall with (x:=I) in check;[|easy].
  unfold acceptable in check.
  rewrite !andb_true_iff,Nat.leb_le,forallb_forall,negb_true_iff,Nat.eqb_neq in check.
  destruct check as [[cap valid] non].
  assert (live:forall i,In i I->B.inside n i).
  { intros i v. specialize (valid _ v).
    rewrite andb_true_iff,!Nat.ltb_lt in valid;easy. }
  assert (eq:forall p, In p (panel n ps I) <-> In p ps /\ Nat.divide p (B.value n I)).
  { intro p. unfold panel;rewrite filter_In,forallb_forall,B.common.
    split;intros [a b];split;try easy;intros i u;
      apply (tested n p i small (ok _ a) (Nat.lt_le_incl _ _ (proj2 (live _ u))));auto. }
  assert (bad:B.value n I<>1).
  { assert (ex:exists p,In p (panel n ps I)).
    { destruct (panel n ps I) as [|p l];[easy|exists p;left;easy]. }
    destruct ex as [p m]. apply eq in m. destruct m as [a b].
    intro e;rewrite e in b;exact (B.noUnit p (ok _ a) b). }
  destruct (T I (conj cap live) bad) as [q [m [_ a]]].
  exists q;split;[exact m|apply eq;split;[|easy]].
  apply in_map_iff in m. destruct m as [p [<- _]];apply inside.
Qed.

(* Same pivot as the two-arrow comparison in #037. Every successful
   checklist hits the first demand, and can be reordered to do so first. *)
Definition remaining p (ms:family) := filter (fun m=>negb (occurs p m)) ms.
Lemma shrink p m ms X (ok:meets X (m::ms)) :
    meets (remove Nat.eq_dec p X) (remaining p ms).
Proof.
  intros t h;apply filter_In in h. destruct h as [v e].
  destruct (ok t (or_intror v)) as [q [y z]].
  exists q;split;[apply in_in_remove;[|easy]|easy].
  intro eq;subst q;apply membership in z;rewrite z in e;easy.
Qed.
Lemma shrink_all p ms X (ok:meets X ms) :
    meets (remove Nat.eq_dec p X) (remaining p ms).
Proof.
  intros t h;apply filter_In in h. destruct h as [v e].
  destruct (ok t v) as [q [y z]].
  exists q;split;[apply in_in_remove;[|easy]|easy].
  intro eq;subst q;apply membership in z;rewrite z in e;easy.
Qed.
Fixpoint possible (k:nat) (Q:family) :=
  match Q,k with
  | [],_ => true
  | _::_,0 => false
  | m::ms,S j => existsb (fun p=>possible j (remaining p ms)) m
  end.
Lemma sound k Q X (ok:meets X Q) (cap:length X<=k) : possible k Q=true.
Proof.
  revert Q X ok cap;induction k as [|k IH];intros [|m ms] X h l;try reflexivity.
  - destruct (h m (or_introl eq_refl)) as [p [a _]].
    destruct X;[easy|cbn [length] in l;lia].
  - destruct (h m (or_introl eq_refl)) as [p [a b]].
    cbn [possible];apply existsb_exists;exists p;split;[easy|].
    apply IH with (X:=remove Nat.eq_dec p X);[exact (shrink _ _ _ _ h)|].
    pose proof (@remove_length_lt _ Nat.eq_dec X p a);lia.
Qed.
Definition witness n k ps b tests :=
  forallb (acceptable n k ps) tests &&
    negb (possible (b-1) (menus n ps tests)).
Theorem minimum n k ps f b tests S0 (small:n<=820) (red:reduction n ps f)
   (check:witness n k ps b tests=true) (srv:B.serves n k S0) :
    b<=length S0.
Proof.
  unfold witness in check;rewrite andb_true_iff,negb_true_iff in check.
  destruct check as [a h]. destruct (le_dec b (length S0));[easy|].
  pose proof (required n k _ _ _ _ small red a srv) as ok.
  pose proof (sound (b-1) _ (map f S0) ok ltac:(rewrite length_map;lia)) as u.
  rewrite h in u;easy.
Qed.

Fixpoint bothPossible (b c:nat) (P Q:family) :=
  match P,b,c with
  | [],_,_ => possible c Q
  | m::ms, S x, S y =>
      existsb (fun p=>bothPossible x y (remaining p ms) (remaining p Q)) m
  | _,_,_=>false
  end.

Theorem joint b c P Q X Y (run:meets X P) (later:meets Y Q)
   (low:length X<=b) (high:length Y<=c) (keep:incl X Y) : bothPossible b c P Q=true.
Proof.
  revert c P Q X Y run later low high keep. induction b as [|b IH];
    intros c [|m ms] Q X Y run later low high keep.
  - exact (sound _ _ _ later high).
  - destruct (run m (or_introl eq_refl)) as [p [xp _]].
    destruct X;[easy|cbn [length] in low;lia].
  - exact (sound _ _ _ later high).
  - destruct (run m (or_introl eq_refl)) as [p [xp use]].
    pose proof (keep _ xp) as yp.
    destruct c as [|c];[destruct Y;[easy|cbn [length] in high;lia]|].
    cbn [bothPossible]. apply existsb_exists;exists p;split;[easy|].
    apply (IH c _ _ _ _ (shrink p _ _ _ run) (shrink_all p _ _ later)).
    + pose proof (@remove_length_lt _ Nat.eq_dec X p xp);lia.
    + pose proof (@remove_length_lt _ Nat.eq_dec Y p yp);lia.
    + intros v h. apply in_remove in h. destruct h;apply in_in_remove;auto.
Qed.

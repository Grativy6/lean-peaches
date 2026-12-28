From Stdlib Require Import List Arith PeanoNat Bool Lia.
Require Import FirstCatch PrimeWalk.
Import ListNotations.
Require Import PrimeClasses.

(* A selection of columns fools D if it misses every member of D,
   while keeping a common prime p. In this search ps is fixed across
   all budgets. A column is known only by which of its primes divide it. *)
Definition keep (v ds:list nat) := filter (fun x=>occurs x v) ds.
Fixpoint avoid (k:nat) (C:list (list nat)) (ds:list nat) : bool :=
  match ds,k with
  | [],_ => true
  | _::_,0 => false
  | d::tail,S j => existsb
      (fun v=> if occurs d v then false else avoid j C (keep v tail)) C
  end.
Definition misses (I:list (list nat)) ds :=
  forall d, In d ds -> exists v,In v I /\ ~In d v.
Lemma avoid_sound k C ds I (cap:length I<=k) (inC:incl I C) (miss:misses I ds) :
    avoid k C ds=true.
Proof.
  revert ds I cap inC miss.
  induction k as [|j IH];intros [|d ds] I cap H miss;try reflexivity.
  - destruct (miss d (or_introl eq_refl)) as [v [m _]].
    destruct I;[easy|cbn [length] in cap;lia].
  - destruct (miss d (or_introl eq_refl)) as [v [m no]].
    cbn [avoid];apply existsb_exists;exists v;split;[apply H;easy|].
    destruct (occurs d v) eqn:E;[apply membership in E;easy|].
    apply in_split in m. destruct m as [l [r ->]].
    apply IH with (I:=l++r).
    + rewrite length_app in cap |- *;cbn [length] in cap;lia.
    + intros u h;apply H. apply in_app_or in h;apply in_or_app;cbn [In];tauto.
    + intros x m. apply filter_In in m. destruct m as [m a]. apply membership in a.
      destruct (miss x (or_intror m)) as [w [h b]].
      exists w;split;[|easy]. apply in_app_or in h;apply in_or_app.
      destruct h as [h|[<-|h]];tauto.
Qed.

Definition relevant C p :=
  map fst (filter (fun b:bucket=>occurs p (fst b)) C).
Definition protects k ps C ds :=
   every (fun p=> if occurs p ds then true else negb (avoid k (relevant C p) ds)) ps.

Lemma in_sig n ps i p (small:n<=820)
    (ok:forall q,In q ps -> D.prime q) (hi:B.inside n i) :
    In p (signature n ps i) <-> In p ps /\ Nat.divide p (B.bin n i).
Proof.
  unfold signature;rewrite filter_In. destruct (in_dec Nat.eq_dec p ps) as [a|a];[|tauto].
  rewrite tested by (auto;unfold B.inside in hi;lia);tauto.
Qed.

Theorem protects_ok n ps f k ds (red:reduction n ps f) (small:n<=820)
    (sub:incl ds ps) (H:protects k ps (classes n ps) ds=true) : B.serves n k ds.
Proof.
  intros I [cap valid] bad.
  destruct (insidePool n ps f red k I (conj cap valid) bad) as [p [mem dvd]].
  destruct red as [ok _].
  unfold protects in H;rewrite each_true in H;specialize (H p mem).
  destruct (occurs p ds) eqn:E.
  - apply membership in E. exists p;split;[easy|split;auto].
  - set (X:=map (signature n ps) I).
    assert (contained:incl X (relevant (classes n ps) p)).
    { intros v h. apply in_map_iff in h. destruct h as [i [<- m]].
      destruct (grouped n ps _ i (proj2 (inside_iff _ _) (valid _ m))) as [z [here [_ eq]]].
      unfold relevant;apply in_map_iff;exists z;split;[easy|].
      apply filter_In;split;[easy|rewrite eq;apply membership].
      apply (in_sig _ _ _ _ small ok (valid _ m)).
      split;[easy|exact (proj1 (B.common _ _ _) dvd _ m)]. }
    destruct (existsb (fun d=>forallb (occurs d) X) ds) eqn:G.
    + apply existsb_exists in G. destruct G as [d [m all]].
      exists d;split;[easy|split;[auto|]]. apply B.common.
      intros i hi. apply forallb_forall with (x:=signature n ps i) in all;[|apply in_map;easy].
      apply membership in all. apply (proj1 (in_sig _ _ _ _ small ok (valid _ hi))) in all;easy.
    + assert (A:misses X ds).
      { intros d hd.
        destruct (existsb (fun v=>negb (occurs d v)) X) eqn:W.
        - apply existsb_exists in W. destruct W as [v [m u]].
          exists v;split;[easy|rewrite <-membership;apply negb_true_iff in u;congruence].
        - exfalso;apply not_true_iff_false in G,W;apply G,existsb_exists.
          exists d;split;[easy|]. apply forallb_forall;intros v hv.
          destruct (occurs d v) eqn:e;[easy|].
          exfalso;apply W,existsb_exists;exists v;rewrite e;easy. }
      pose proof (avoid_sound k _ _ X ltac:(unfold X;rewrite length_map;exact cap)
        contained A) as D0. rewrite D0 in H;easy.
Qed.

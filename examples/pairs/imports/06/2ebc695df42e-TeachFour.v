From Stdlib Require Import List Arith PeanoNat Bool Lia.
Require Import FirstCatch PrimeWalk.
Import ListNotations.
Require Import PrimeClasses.
Require Import ColumnCover PanelMenus.
Require Import GrowingLists Panels820.
Require Import Fork820.
Require Import SixQuestions.

Definition threeCards : family := [[410;260;15];[328;260;15];[82;20;344]].
Definition threeStock := [15;20;82;260;328;344;410].
Definition fourCards : family := [[15;260;41];[15;260;82];[15;260;164];[15;260;410]].
Definition fourStock := [15;41;82;164;260;410].

Definition union (W:family) := flat_map (fun I=>I) W.
Definition allHit p I := forallb (tick 820 p) I.
Definition offers (W:family) S :=
  occurs 15 S && forallb (fun i=>occurs i S) (union W) &&
  forallb (fun i=>occurs i (union W)) S &&
  forallb (fun I=>(length I<=?3) && forallb (fun i=>(0<?i) && (i<?820)) I &&
    forallb (fun p=>negb (allHit p I)) core) W &&
  forallb (fun p=>Bool.eqb (forallb (allHit p) W) (occurs p four)) limitPrimes.
Lemma accepted p I (pr:D.prime p) (valid:B.valid 820 3 I) :
    allHit p I=true <-> Nat.divide p (B.value 820 I).
Proof.
  unfold allHit;rewrite forallb_forall,B.common.
  split;intros k i u;apply (tested _ p i (Nat.le_refl _) pr (Nat.lt_le_incl _ _ (proj2 (proj2 valid _ u))));auto.
Qed.
Lemma tabulate ps W (h:forall I,In I W->B.valid 820 3 I)
    (check:forallb (fun p=>Bool.eqb (forallb (allHit p) W) (occurs p four)) ps=true)
    p (m:In p ps) (pr:D.prime p) :
    (forall I,In I W -> Nat.divide p (B.value 820 I)) <-> In p four.
Proof.
  apply forallb_forall with (x:=p) in check;[|easy].
  rewrite Bool.eqb_true_iff in check. rewrite <-membership,<-check,forallb_forall.
  split;intros D0 I w;apply (accepted p I pr (h I w));auto.
Qed.
Lemma cert W S (T:offers W S=true) : teaches W S.
Proof.
  unfold offers in T.
  destruct (proj1 (andb_true_iff _ _) T) as [R cells];clear T.
  rewrite !andb_true_iff,membership,!forallb_forall in R.
  destruct R as [[[z a] b] checks].
  assert (loc:uses W S).
  { intro i;split;[intro m;apply in_flat_map;apply membership;apply b;easy|].
    intro m. apply membership,a. apply in_flat_map;easy. }
  assert (h:forall I,In I W -> B.valid 820 3 I /\ forall p,In p core -> ~Nat.divide p (B.value 820 I)).
  { intros I m;specialize (checks I m).
    rewrite !andb_true_iff,Nat.leb_le,!forallb_forall in checks.
    destruct checks as [[cap bounds] co].
    assert (v:B.valid 820 3 I).
    { split;[easy|intros i e;specialize (bounds i e);rewrite andb_true_iff,!Nat.ltb_lt in bounds;easy]. }
    split;[easy|]. intros p k. specialize (co p k);apply negb_true_iff in co.
    rewrite <- (accepted _ _ (proj2 (designated core ltac:(vm_compute;easy)) p k) v);congruence. }
  assert (correct:showsAll W).
  { intros p pr.
    destruct (le_dec p 820) as [small|large].
    - exact (tabulate limitPrimes W (fun I m=>proj1 (h I m)) cells p
        (proj2 (limit_ok p) (conj pr small)) pr).
    - split.
      + intro u. destruct (proj1 (loc 15) z) as [I [m use]].
        pose proof (proj1 (B.common 820 I p) (u I m) 15 use) as d.
        exfalso;exact (cannot p 820 15 pr ltac:(lia) ltac:(lia) d).
      + intro u;cbn [four In] in u;lia. }
  split;[|easy]. intros I m. destruct (h _ m) as [v D0]. split;[easy|split;[|easy]].
  assert (pr:D.prime 269) by (apply primal;vm_compute;easy).
  pose proof (proj2 (correct 269 pr) (or_introl eq_refl) I m) as d.
  intro e;rewrite e in d;exact (B.noUnit _ pr d).
Qed.

Lemma first : teaches threeCards threeStock.
Proof. apply cert;vm_compute;easy. Qed.
Lemma second : teaches fourCards fourStock.
Proof. apply cert;vm_compute;easy. Qed.
Theorem optimal e u : feasible e u <->
    3<=e /\ 6<=u /\ (4<=e \/ 7<=u).
Proof.
  split.
  - intros [W [S [a [b z]]]]. pose proof (prices _ _ z);lia.
  - intros [a [b [h|h]]].
    + exists fourCards,fourStock;exact (conj h (conj b second)).
    + exists threeCards,threeStock;exact (conj a (conj h first)).
Qed.

(* Include both apparently replaced primes as separate labels here. *)
Definition larger := 269::809::pool.
Lemma bigger : exists f,reduction 820 larger f.
Proof. apply pool_ok;[exact (Nat.le_refl _)|vm_compute;reflexivity]. Qed.
Lemma passAll :
  forallb (fun p=>protects 3 larger (classes 820 larger) (p::core)) four=true.
Proof. vm_compute;reflexivity. Qed.
Lemma full_list : incl (four++core) larger.
Proof.
  assert (sub:forallb (fun q=>occurs q larger) (four++core)=true) by (vm_compute;reflexivity).
  intros p h;apply membership;exact (proj1 (forallb_forall _ _) sub p h).
Qed.
Lemma prFour : forall p,In p four -> D.prime p.
Proof. exact (proj2 (designated four ltac:(vm_compute;reflexivity))). Qed.

Theorem candidates p : (D.prime p /\ B.serves 820 3 (p::core)) <-> In p four.
Proof.
  split.
  - intros [pr H]. apply (proj1 (proj1 (proj2 first) p pr)).
    intros I m. destruct (proj1 first I m) as [v [bad miss]].
    destruct (H _ v bad) as [q [[<-|mem] [pq d]]];[exact d|exfalso;apply (miss q mem);exact d].
  - intro h. split;[exact (prFour p h)|].
    destruct bigger as [f red].
    assert (sub:incl (p::core) larger).
    { intros q [<-|m];apply full_list,in_or_app;auto. }
    exact (protects_ok 820 larger f 3 (p::core) red (Nat.le_refl _) sub
      (proj1 (forallb_forall _ _) passAll p h)).
Qed.

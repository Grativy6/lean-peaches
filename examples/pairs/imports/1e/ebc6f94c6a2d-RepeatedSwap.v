From Stdlib Require Import List Arith PeanoNat Lia.
Require FlatRoster DeeperRows VoteOverlap.
Import ListNotations.
From Stdlib Require Import Bool.
Require Import FirstCatch PrimeWalk ColumnRead SixAddresses.
Require Import MenuBounds BlockReader TwoInRange.

Definition rim j := match j with 0=>4 | S i=>boundary i end.
Fixpoint route a j :=
 match j with 0=>[1;a;6] | S i=>(boundary (S i)-1)::route a i end.
Definition flex N L c := exists t d R, length R<=c /\ names L t R /\
    forall n p g,eligible n p g -> step n p<=N -> clear n p g ->
      exists i,In i L /\ good n p g i t d.
Definition absent N L p := exists s,0<s /\ s<=N /\ s<p /\ D.prime p /\
      forall i, In i L -> i<s \/ p<=i.
Definition witness j a k :=
  exists P,NoDup P /\ length P=k /\
    forall p,In p P -> p<boundary j /\ absent (rim j) (route a j) p.
Definition supplies j a k :=
  exists t d R, length R<=k /\ names (route a j) t R /\
    (forall i, In i (route a j) -> t i<=i /\ i<boundary j) /\
    forall n p g,eligible n p g -> step n p<boundary j -> clear n p g ->
      exists i,In i (route a j) /\ good n p g i t d.
Definition sharp j a k := witness j a k /\ supplies j a k.

Theorem cost j a k N c (h:sharp j a k) (lo:rim j<=N) (hi:N<boundary j) :
    flex N (route a j) c <-> k<=c.
Proof.
  destruct h as [[P [U [E A]]] [t [d [R [size [rep [_ works]]]]]]].
  split.
  - intros [tag [dec [T [cap [lab run]]]]].
    assert (sub:incl P (map (fun z=>dec z 1) T)).
    { intros p m. destruct (A p m) as [_ [s [a' [b [l [pr miss]]]]]].
      destruct (cleanAt _ _ a' l pr) as [H [K pre]].
      destruct (run _ _ _ H ltac:(lia) pre) as [i [mem [_ [goodI y]]]].
      rewrite (unit _ _ _ a' l pr goodI (miss i mem)) in y.
      apply in_map_iff;exists (tag i);split;[easy|auto]. }
    pose proof (NoDup_incl_length U sub) as v;rewrite E,length_map in v;lia.
  - intro le;exists t,d,R;split;[lia|split;[easy|]].
    intros n p g H bound;apply works;[easy|lia].
Qed.

Lemma initial_old : sharp 0 3 2.
Proof.
  split.
  - exists [3;5]. split;[repeat constructor;cbn [In];intuition discriminate|split;[easy|]].
    intros p [<-|[<-|[]]];split;try (cbn [boundary];lia).
    + exists 2;cbn [rim route In];split;[lia|split;[lia|split;[lia|split;[apply primal;easy|intros;lia]]]].
    + exists 4;cbn [rim route In];split;[lia|split;[lia|split;[lia|split;[apply primal;easy|intros;lia]]]].
  - exists (ink true),(decode true),[0;6].
    split;[easy|split;[intros i [<-|[<-|[<-|[]]]];vm_compute;tauto|]].
    split;[intros i [<-|[<-|[<-|[]]]];vm_compute;lia|].
    intros n p g H hi pre. cbn [boundary] in hi.
    exists (pick true (step n p));split;[|apply (fixed_policy true n p g H ltac:(lia) pre)].
    unfold pick;rewrite (proj2 (Nat.leb_le (step n p) 6) ltac:(lia));cbn [route In].
    unfold oldChoice;destruct (step n p<=?3),(step n p=?1);tauto.
Qed.
Lemma initial_new : sharp 0 2 1.
Proof.
  split.
  - exists [5]. split;[repeat constructor;easy|split;[easy|]].
    intros p [<-|[]];split;[cbn [boundary];lia|].
    exists 4;cbn [rim route In];split;[lia|split;[lia|split;[lia|split;[apply primal;easy|intros;lia]]]].
  - exists (fun _:nat=>0),(fun _:nat=>plain 5),[0].
    split;[easy|split;[intros;left;easy|]].
    split;[intros i [<-|[<-|[<-|[]]]];cbn [boundary];lia|].
    intros n p g H hi pre. exists (lowChoice (step n p));split.
    + unfold lowChoice;destruct (step n p=?1),(step n p=?2);cbn [route In];tauto.
    + exact (baseNew _ _ _ H pre (proj1 (Nat.lt_succ_r _ _) hi)).
Qed.

Lemma increasing j : boundary j < boundary (S j).
Proof.
  cbn [boundary]. pose proof (proj1 (soon (boundary j))).
  pose proof (proj1 (soon (after (boundary j))));lia.
Qed.

Theorem advance j a k : sharp j a k -> sharp (S j) a (S k).
Proof.
  intros [[P [U [E A]]] [t [d [R [size [rep [sites ok]]]]]]].
  set (s:=boundary j). set (q:=after s). set (z:=boundary (S j)-1).
  assert (L:0<s) by (unfold s;pose proof (marked j);lia).
  destruct (soon s) as [sq [pq _]]. fold q in sq,pq.
  assert (qz:q<=z) by (unfold z;cbn [boundary];pose proof (proj1 (soon q));
      unfold q,s in *;lia).
  assert (rl:rim j<=s).
  { subst s. destruct j;[cbn;lia|apply Nat.lt_le_incl,increasing]. }
  assert (route_eq:route a (S j)=z::route a j) by reflexivity.
  split.
  - exists (q::P). split.
    + constructor;[intro X;destruct (A _ X) as [H _];fold s in H;lia|exact U].
    + split;[cbn [length];lia|]. intros p [<-|mem].
      * split;[unfold z in *;lia|]. exists s. split;[lia|split;[easy|split;[lia|split;[easy|]]]].
        rewrite route_eq;intros i [<-|m];[lia|left;exact (proj2 (sites i m))].
      * destruct (A _ mem) as [lt [r [pos [lo [pr [b alone]]]]]]. fold s in lt.
        split;[unfold z in *;lia|]. exists r. change (rim (S j)) with s. rewrite route_eq.
        split;[easy|split;[lia|split;[easy|split;[easy|]]]].
        intros i [<-|m];[lia|apply alone;easy].
  - exists (fun i=>if i=?z then z else t i),
      (fun i=>if i=?z then readAt q z else d i),(z::R).
    rewrite route_eq. split;[cbn [length];lia|split].
    + intros i m. destruct (i=?z) eqn:e;[left;easy|right;apply rep].
      apply Nat.eqb_neq in e;destruct m;[lia|easy].
    + split.
      * intros i [<-|m];[rewrite Nat.eqb_refl;unfold z;pose proof (marked (S j));lia|].
        destruct (sites i m) as [T H]. fold s in H.
        rewrite (proj2 (Nat.eqb_neq i z) ltac:(lia)). unfold z in *;lia.
      * intros n p g C h pre. destruct (lt_dec (step n p) s) as [l|l].
        -- destruct (ok n p g C l pre) as [i [m G]]. exists i;split;[right;easy|].
           destruct (sites i m) as [u v];fold s in v.
           unfold good;rewrite (proj2 (Nat.eqb_neq i z) ltac:(lia)),
             (proj2 (Nat.eqb_neq (t i) z) ltac:(lia));exact G.
        -- exists z;split;[left;easy|]. unfold good;rewrite Nat.eqb_refl,Nat.eqb_refl.
           exact (serve s n p g z C pre ltac:(lia) ltac:(unfold z;lia) (fits double j)).
Qed.

Theorem recurring j : sharp j 3 (j+2) /\ sharp j 2 (j+1).
Proof.
  induction j as [|j [a b]];[exact (conj initial_old initial_new)|].
  exact (conj (advance _ _ _ a) (advance _ _ _ b)).
Qed.
Lemma exact_length a j : length (route a j)=3+j.
Proof. induction j;[easy|cbn [route length];lia]. Qed.
Theorem threshold N j (lo:rim j<=N) (hi:N<boundary j) : lower N=3+j.
Proof.
  assert (a:4<=N) by (destruct j;cbn [rim] in lo;[lia|pose proof (marked j);lia]).
  pose proof (pi_mono N (boundary j-1) ltac:(lia)) as upper.
  rewrite two_steps in upper.
  assert (l:2+2*j<=pi N).
  { destruct j as [|j].
    - apply (pi_mono 4 N a).
    - cbn [rim] in lo. pose proof (pi_mono _ _ lo) as h.
      unfold pi in h. rewrite (primes_step _ (proj2 (marked j))) in h.
      cbn [length] in h. pose proof (two_steps j) as e. unfold pi in e |- *;lia. }
  unfold lower. rewrite (proj2 (Nat.leb_gt N 1) ltac:(lia)),(proj2 (Nat.leb_gt N 3) ltac:(lia)).
  pose proof (Nat.div_mod (pi N) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (pi N) 2 ltac:(lia));lia.
Qed.

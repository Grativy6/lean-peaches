From Stdlib Require Import List Arith PeanoNat Lia.
Require FlatRoster DeeperRows VoteOverlap.
Import ListNotations.
From Stdlib Require Import Bool.
Require Import FirstCatch PrimeWalk ColumnRead SixAddresses.
Require Import MenuBounds.

(* Isolate the sole spacing input to the upper bound. *)
Definition twoAfter := forall s,6<=s -> after (after s)<=2*s.

Lemma fits (h:twoAfter) j : boundary (S j)-1<=limit (boundary j).
Proof.
  unfold limit;cbn [boundary].
  pose proof (marked j). pose proof (proj1 (soon (boundary j))).
  specialize (h (boundary j) ltac:(lia));lia.
Qed.
Definition book t :=
 if t=?0 then plain 5 else readAt (after t) (after (after t)-1).
Definition ready j (f t:nat->nat) L R :=
  length L<=3+j /\ length R<=1+j /\ In 0 R /\ names L t R /\
  (forall i,In i L -> i<boundary j) /\
  (forall i,boundary j<=i -> t i=0) /\
  policy (boundary j-1) f t book L.

Theorem joined (tw:twoAfter) j : exists f t L R, ready j f t L R.
Proof.
  induction j as [|j IH].
  - exists lowChoice,(fun _=>0),[1;2;6],[0].
    unfold ready;split;[easy|split;[easy|split;[left;easy|split;[intros i _;left;easy|]]]].
    split;[intros i m;cbn [In] in m;cbn [boundary];lia|split;[easy|]].
    intros n p g H cap pre. split.
    + unfold lowChoice. destruct (step n p=?1),(step n p=?2);cbn [In];tauto.
    + exact (baseNew _ _ _ H pre cap).
  - destruct IH as [f [t [L [R [a [b [z [u [v [w ok]]]]]]]]]].
    set (s:=boundary j). set (q:=boundary (S j)-1).
    pose proof (marked j) as [pos _]. fold s in pos.
    assert (sq:s<=q).
    { unfold q;cbn [boundary];fold s. pose proof (proj1 (soon s)).
      pose proof (proj1 (soon (after s)));lia. }
    exists (fun x=>if x <? s then f x else q),(fun i=>if i=?q then s else t i),
       (q::L),(s::R).
    split;[cbn [length];lia|split;[cbn [length];lia|split;[right;easy|]]].
    split.
    + intros i m. destruct (i=?q) eqn:E;[left;easy|right].
      apply u. apply Nat.eqb_neq in E. destruct m;[lia|easy].
    + split.
      * intros i [<-|y];[unfold q;pose proof (marked (S j));lia|].
        specialize (v _ y). unfold q,s in *;lia.
      * split.
        -- intros i high. destruct (i=?q) eqn:E;[apply Nat.eqb_eq in E;unfold q in *;lia|].
           apply w;unfold q,s in *;lia.
        -- intros n p g C cap pre.
           destruct (step n p <? s) eqn:E.
           ++ apply Nat.ltb_lt in E.
              destruct (ok _ _ _ C ltac:(unfold s in E;lia) pre) as [mem G].
              split;[right;easy|]. unfold good.
              specialize (v _ mem). fold s in v. rewrite (proj2 (Nat.eqb_neq (f (step n p)) q) ltac:(lia));exact G.
           ++ apply Nat.ltb_ge in E. split;[left;easy|]. unfold good;rewrite Nat.eqb_refl.
              unfold book. rewrite (proj2 (Nat.eqb_neq s 0) ltac:(lia)).
              exact (serve s n p g q C pre E cap (fits tw j)).
Qed.

Definition later N j := filter (fun p=>boundary j<=?p) (primes N).
Definition endpoint p := after p-1.

Lemma through n s (h:s<=n) :
    filter (fun p=>p<=?s) (primes n)=primes s.
Proof.
  induction h as [|n K IH].
  - etransitivity;[apply filter_ext_in|apply filter_true]. intros x m. apply Nat.leb_le;apply prime_in in m;easy.
  - cbn [primes];destruct (primeb (S n));[|exact IH].
    cbn [filter]. rewrite (proj2 (Nat.leb_gt (S n) s) ltac:(lia));easy.
Qed.
Lemma rest N j : length (later N j)=pi N-(3+2*j).
Proof.
  rewrite <-two_steps. unfold later,pi.
  destruct (le_dec (boundary j-1) N) as [u|u].
  - rewrite <-(through _ _ u). remember (primes N) as l.
    assert (p:forall xs,length (filter (fun x=>boundary j<=?x) xs)+
       length (filter (fun x=>x<=?boundary j-1) xs)=length xs).
    { intro xs;induction xs;[easy|]. cbn [filter]. pose proof (marked j).
      destruct (Nat.leb_spec (boundary j) a),(Nat.leb_spec a (boundary j-1));cbn [length];lia. }
    specialize (p l);lia.
  - pose proof (pi_mono N (boundary j-1) ltac:(lia)). unfold pi in H.
    assert (E:filter (fun p=>boundary j<=?p) (primes N)=[]).
    { etransitivity;[apply filter_ext_in|apply filter_false]. intros x m. apply Nat.leb_gt;apply prime_in in m;lia. }
    rewrite E;cbn;lia.
Qed.

Lemma anchor s j (h:boundary j<=s) :
    exists p, D.prime p /\ boundary j<=p /\ p<=s /\ after p=after s.
Proof.
  induction h as [|s h IH].
  - exists (boundary j);pose proof (marked j);easy.
  - destruct (primeb (S s)) eqn:E.
    + apply primal in E;exists (S s);intuition lia.
    + destruct IH as [p [u [a [b c]]]]. exists p;split;[exact u|split;[lia|split;[lia|]]].
      rewrite c. symmetry;apply which.
      destruct (soon s) as [l [pr k]].
      assert (after s<>S s) by (intro;apply primal in pr;congruence).
      split;[lia|split;[easy|]]. intros q gt pq;apply k;[lia|easy].
Qed.

Theorem enough_sites N b c j (tw:twoAfter)
    (addr:3+j+(pi N-(3+2*j))<=b) (tags:1+j<=c) : tagged N b c.
Proof.
  destruct (joined tw j) as [f [t [L [R [a [cost [z [u [v [w ok]]]]]]]]]].
  exists (fun s=>if s <? boundary j then f s else endpoint s),t,book,
    (L++map endpoint (later N j)),R.
  split;[rewrite length_app,length_map,rest;lia|split;[lia|split]].
  - intros i h. apply in_app_or in h. destruct h as [h|h];[apply u;easy|].
    apply in_map_iff in h. destruct h as [p [<- m]]. unfold later in m.
    apply filter_In in m. destruct m as [m E]. apply Nat.leb_le in E.
    rewrite w;[easy|unfold endpoint;pose proof (proj1 (soon p));lia].
  - intros n p g H cap pre.
    destruct (step n p <? boundary j) eqn:E.
    + apply Nat.ltb_lt in E.
      destruct (ok _ _ _ H ltac:(lia) pre) as [mem T]. split;[apply in_or_app;auto|easy].
    + apply Nat.ltb_ge in E. pose proof H as [[pr [lo hi]] _].
      destruct (anchor _ _ E) as [r [pr' [low [high a']]]].
      pose proof (proj1 (soon (step n p))) as G.
      pose proof (proj2 (proj2 (soon (step n p))) p hi pr) as K.
      split.
      * apply in_or_app;right. apply in_map_iff;exists r.
        split;[unfold endpoint;rewrite a';easy|].
        unfold later;apply filter_In;rewrite prime_in,Nat.leb_le. intuition lia.
      * unfold good,endpoint. rewrite w by lia.
        apply (direct n p g _ 5 H pre);lia.
Qed.

Lemma short_range N b c (h:N<=3) (cost:lower N<=b) (tag:0<N -> 1<=c) : tagged N b c.
Proof.
  destruct (Nat.eq_dec N 0) as [->|u].
  - exists (fun _=>0),(fun _=>0),(fun _ _=>0),[],[].
    split;[cbn;lia|split;[cbn;lia|split;[easy|]]].
    intros n p g C cap;unfold step in cap;lia.
  - exists oldChoice,(fun _=>0),(fun _=>plain 3),(if N<=?1 then [1] else [1;3]),[0].
    split.
    + unfold lower in cost. destruct (N<=?1) eqn:A;cbn [length].
      * apply Nat.leb_le in A;lia.
      * rewrite (proj2 (Nat.leb_le N 3) h) in cost;easy.
    + split;[cbn;apply tag;lia|split;[intros i _;left;easy|]].
      intros n p g C cap pre. split;[|exact (baseOld _ _ _ C pre ltac:(lia))].
      unfold oldChoice;destruct (step n p =? 1) eqn:E,(N<=?1) eqn:F;cbn [In];auto.
      apply Nat.eqb_neq in E;apply Nat.leb_le in F;unfold step in *;lia.
Qed.

Theorem trade (tw:twoAfter) N b c : tagged N b c <->
    lower N<=b /\ (0<N -> 1<=c /\ pi N+1<=b+c).
Proof.
  split;[intro h;split;[exact (address_bound _ _ _ h)|intro a;exact (sum_bound _ _ _ a h)]|].
  intros [x y]. destruct (le_dec N 3) as [H|H];[apply short_range;auto;intros;apply y;auto|].
  specialize (y ltac:(lia)).
  unfold lower in x;rewrite (proj2 (Nat.leb_gt N 1) ltac:(lia)),
     (proj2 (Nat.leb_gt N 3) ltac:(lia)) in x.
  pose proof (pi_mono 4 N ltac:(lia)) as k. change (2<=pi N) in k.
  pose proof (Nat.div_mod (pi N) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (pi N) 2 ltac:(lia)).
  exact (enough_sites N b c (pi N-b) tw ltac:(lia) ltac:(lia)).
Qed.

Lemma six_is_shortest b c : tagged 23 b c -> 6<=b.
Proof. intro h. exact (address_bound _ _ _ h). Qed.

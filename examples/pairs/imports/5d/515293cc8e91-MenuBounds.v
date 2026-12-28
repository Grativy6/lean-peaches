From Stdlib Require Import List Arith PeanoNat Lia.
Require FlatRoster DeeperRows VoteOverlap.
Import ListNotations.
From Stdlib Require Import Bool.
Require Import FirstCatch PrimeWalk ColumnRead SixAddresses.

Definition legal s i := s<=i /\ i<=limit s.
Lemma at_requested N f t d L s (h:policy N f t d L) (a:0<s) (b:s<=N) :
  In (f s) L /\ legal s (f s) /\
  (after s<=f s -> d (t (f s)) 1=after s).
Proof.
  destruct (soon s) as [lt [pr _]].
  destruct (soon (after s)) as [lt' [pr' _]].
  assert (rule:forall p,s<p -> D.prime p ->
    In (f s) L /\ good (caseAt s p) p p (f s) t d).
  { intros p high P. destruct (cleanAt _ _ a high P) as [e [v c]].
    pose proof (h _ _ _ e ltac:(lia) c) as H;now rewrite v in H. }
  destruct (rule _ lt pr) as [reg [_ [lo E]]].
  destruct (rule _ ltac:(exact (Nat.lt_trans _ _ _ lt lt')) pr') as [_ [_ [hi G]]].
  assert (M:f s<s \/ after s<=f s -> d (t (f s)) 1=after s).
  { intro m. now rewrite (unit s _ _ a lt pr lo m) in E. }
  assert (K:~(f s<s \/ after (after s)<=f s)).
  { intro k. rewrite (unit s _ _ a (Nat.lt_trans _ _ _ lt lt') pr' hi k) in G.
    specialize (M ltac:(lia));lia. }
  unfold caseAt in lo. unfold legal,limit;split;[easy|split;[lia|auto]].
Qed.

Lemma ticket_bound {A:Type} (f:nat->A) (src:list nat) (dst:list A) :
  NoDup src -> (forall i,In i src -> In (f i) dst) ->
  (forall i j,In i src -> In j src -> i<j -> f i<>f j) ->
  length src<=length dst.
Proof.
  intros N stays pairs.
  assert (U:NoDup (map f src)).
  { clear stays;induction N as [|x l h k IH];[constructor|].
    cbn [map]. constructor.
    - intro X. apply in_map_iff in X. destruct X as [j [eq u]].
      destruct (Nat.lt_trichotomy x j) as [a|[a|a]].
      + apply (pairs x j (or_introl eq_refl) (or_intror u) a);auto.
      + subst;easy.
      + apply (pairs j x (or_intror u) (or_introl eq_refl) a);auto.
    - apply IH. intros i j a b;apply pairs;right;easy. }
  rewrite <- (length_map f src). apply NoDup_incl_length;[easy|].
  intros x h. apply in_map_iff in h. destruct h as [i [<- p]]. auto.
Qed.

Lemma starts N s (a:0<N) (m:In s (1::primes N)) : 0<s /\ s<=N.
Proof.
  destruct m as [<-|m];[lia|]. apply prime_in in m.
  destruct m as [[l _] h];lia.
Qed.
Definition slot (f t:nat->nat) s : (nat+nat)%type :=
  if f s <? after s then inl (f s) else inr (t (f s)).
Theorem sum_bound N b c (a:0<N) (h:tagged N b c) :
    1<=c /\ pi N+1<=b+c.
Proof.
  destruct h as [f [t [d [L [R [size [cost [ok acts]]]]]]]].
  split.
  - pose proof (ok _ (proj1 (at_requested _ _ _ _ _ 1 acts ltac:(lia) a))) as K.
    destruct R;[easy|cbn [length] in cost;lia].
  - set (out:=map (@inl nat nat) L++map (@inr nat nat) R).
    assert (T:length (1::primes N)<=length out).
    { apply (ticket_bound (slot f t)).
      - constructor;[rewrite prime_in;intros [[U _] _];lia|apply distinct].
      - intros i m. destruct (starts _ _ a m) as [l u].
        destruct (at_requested _ _ _ _ _ i acts l u) as [h _].
        apply in_or_app;unfold slot. destruct (f i <? after i).
        + left;apply in_map;easy.
        + right;apply in_map,ok;easy.
      - intros i j x y z. destruct (starts _ _ a x) as [l u].
        destruct (starts _ _ a y) as [l' u'].
        destruct (at_requested _ _ _ _ _ i acts l u) as [_ [_ cost1]].
        destruct (at_requested _ _ _ _ _ j acts l' u') as [_ [[k _] cost2]].
        destruct (soon i) as [_ [_ bound]].
        assert (A:after i<=j) by (apply bound;[easy|destruct y as [<-|y];[lia|apply prime_in in y;easy]]).
        destruct (soon j) as [B0 _].
        unfold slot. destruct (f i <? after i) eqn:e,(f j <? after j) eqn:v;try discriminate.
        + apply Nat.ltb_lt in e. intro E;injection E;lia.
        + apply Nat.ltb_ge in e. apply Nat.ltb_ge in v.
          specialize (cost1 e). specialize (cost2 v).
          intro E;injection E as E. rewrite E in cost1;lia. }
    unfold out in T;rewrite length_app,!length_map in T;cbn [length] in T. unfold pi;lia.
Qed.

Fixpoint boundary j :=
  match j with 0 => 7 | S i => after (after (boundary i)) end.
Lemma marked j : 7<=boundary j /\ D.prime (boundary j).
Proof.
  induction j as [|j IH];[split;[easy|apply primal;easy]|].
  cbn [boundary]. destruct (soon (boundary j)) as [l _].
  destruct (soon (after (boundary j))) as [h [p _]]. split;[lia|easy].
Qed.
Lemma two_steps j : pi (boundary j - 1) = 3+2*j.
Proof.
  induction j as [|j IH];[vm_compute;easy|].
  unfold pi in *;cbn [boundary]. rewrite before_after.
  rewrite (primes_step _ (proj1 (proj2 (soon (boundary j))))),before_after.
  rewrite (primes_step _ (proj2 (marked j))). cbn [length];lia.
Qed.
Definition block i := match i with 0=>1 | 1=>2 | 2=>4 | S (S (S j))=>boundary j end.
Lemma apart i : limit (block i)<block (S i).
Proof.
  unfold limit. destruct i as [|[|[|j]]];cbn [block].
  - rewrite after1;lia.
  - rewrite after2;lia.
  - assert (a:after 4=5) by (apply isNext;easy). rewrite a,after5.
    change (Nat.min (5+4-2) (7-1)<7);lia.
  - cbn [boundary]. pose proof (proj1 (soon (after (boundary j))));lia.
Qed.
Lemma climbing i j : i<=j -> block i<=block j.
Proof.
  intro le. induction le as [|j le h];[lia|].
  pose proof (apart j). unfold limit in *.
  pose proof (proj1 (soon (block j))). pose proof (proj1 (soon (after (block j)))).
  assert (0<block j) by (destruct j as [|[|[|k]]];cbn [block];try lia;pose proof (marked k);lia).
  lia.
Qed.
Theorem separated N b c (h:tagged N b c) : N<block b.
Proof.
  destruct h as [f [t [d [L [R [size [_ [_ acts]]]]]]]].
  destruct (lt_dec N (block b)) as [|k];[easy|].
  assert (chosen:forall i,In i (seq 0 (S b)) -> In (f (block i)) L /\ legal (block i) (f (block i))).
  { intros i g. apply in_seq in g.
    pose proof (climbing 0 i ltac:(lia)). pose proof (climbing i b ltac:(lia)).
    change (1<=block i) in H.
    pose proof (at_requested _ _ _ _ _ (block i) acts H ltac:(lia));tauto. }
  assert (impossible:length (seq 0 (S b))<=length L).
  { apply (ticket_bound (fun i=>f (block i))).
    - apply seq_NoDup.
    - intros i u;exact (proj1 (chosen i u)).
    - intros i j x y z. destruct (chosen i x) as [_ [_ a]]. destruct (chosen j y) as [_ [l _]].
      pose proof (apart i);pose proof (climbing _ _ z);lia. }
  rewrite length_seq in impossible;lia.
Qed.

Definition lower N :=
  if N<=?1 then N else if N<=?3 then 2 else 2+pi N/2.

Theorem address_bound N b c (h:tagged N b c) : lower N<=b.
Proof.
  pose proof (separated _ _ _ h) as H.
  unfold lower. destruct (N<=?1) eqn:I.
  - apply Nat.leb_le in I. destruct b;cbn [block] in H;lia.
  - apply Nat.leb_gt in I. destruct (N<=?3) eqn:J.
    + apply Nat.leb_le in J. destruct b as [|[|b]];cbn [block] in H;lia.
    + apply Nat.leb_gt in J. destruct b as [|[|[|j]]];cbn [block] in H;try lia.
      pose proof (pi_mono N (boundary j-1) ltac:(lia)) as E.
      rewrite two_steps in E. pose proof (Nat.div_mod (pi N) 2 ltac:(lia));lia.
Qed.

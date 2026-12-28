(* For six early lamps the two not heard by the selector are listed
   first. One route for each visible word v is allowed. *)
From Stdlib Require Import List Arith Lia Bool PeanoNat.
Require Import VoteOverlap Paths Middle LampDesk OneWire AllLit.
Import ListNotations.

Definition reads h p := forall x y,skipn h x=skipn h y -> pick p x=pick p y.
Definition room n h := exists q p,valid n 6 q p /\ reads h p.
Definition zero (v:mask) := false::false::v.
Definition left (v:mask) := true::false::v.
Definition right (v:mask) := false::true::v.
Definition top (v:mask) := true::true::v.
Definition block (f:mask->nat) v :=
  f (zero v)+f (left v)+(f (right v)+f (top v)).
Definition A f v := if (f (zero v)=?1) && (2<=?block f v) then 1 else 0.
Definition B (f:mask->nat) v :=
  if (f (left v)=?1) && (f (right v)=?1) && (f (top v)=?1) then 1 else 0.
Definition D f v := if block f v<=?1 then 1 else 0.
Definition thin (g:mask->nat) :=
  forall u v, below u v -> u<>v -> g v=1 -> g u=0.

Lemma middle_bound d g : thin g -> (forall v,g v<=1) -> mass d g<=seats d 0.
Proof.
  intros T S. apply compare_cube.
  intros b n c [E [W L]]. destruct n;[easy|].
  apply Nat.le_trans with (m:=1).
  - apply separate with (paint:=fun _=>0);[auto|intros;lia|].
    intros i j I J U V. exfalso.
    assert (N : c i<>c j).
    { intro h. pose proof (W i ltac:(lia)) as P. rewrite h in P. specialize (W j J);lia. }
    pose proof (T _ _ (L i j ltac:(lia) J) N V);lia.
  - pose proof (Nat.div_mod (d+1-0) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (d+1-0) 2 ltac:(lia)).
    apply segment with (b:=low d 0-b);unfold low;[lia|].
    intros i K. specialize (W i ltac:(lia)). rewrite active;[easy|].
    unfold layer,low;lia.
Qed.
Lemma mass_le d (f g:mask->nat) : (forall x,length x=d -> f x<=g x) -> mass d f<=mass d g.
Proof.
  revert f g. induction d;intros;[apply H;easy|]. cbn [mass]. apply IHd.
  intros;apply Nat.add_le_mono;apply H;cbn;lia.
Qed.
Lemma base4 f v : length v=4 -> f v=1 -> 1<=mass 4 f.
Proof.
  intros L U. pose proof (singleton v) as E. rewrite L in E.
  rewrite <-E at 1. apply mass_le. intros x _.
  destruct (eqM x v) as [->|ne];[rewrite U;apply size1|rewrite member0 by (cbn;intuition);lia].
Qed.

Fixpoint inclB (x y:mask) :=
 match x,y with
 | [],_=>true
 | _::_,[]=>false
 | a::xs,b::ys=>(negb a || b) && inclB xs ys
 end.
Lemma covered x y : inclB x y=true -> below x y.
Proof.
  revert y. induction x as [|a x ih];intros y H.
  - intros [|k];easy.
  - destruct y as [|b y];[easy|]. cbn in H. apply andb_true_iff in H as [L M].
    apply prefix;[destruct a,b;easy|auto].
Qed.

Lemma double_count d v : length v=d -> mass d (fun x=>if inclB x v then 1 else 0)=2^wt v.
Proof.
  revert v. induction d;intros [|[|] v] L;try easy;cbn in L.
  - cbn. rewrite plus_mass,IHd by lia. lia.
  - cbn. rewrite plus_mass,mass0,IHd by lia;lia.
Qed.

Definition void4 : mask := [false;false;false;false].
Lemma none_lit v : below void4 v.
Proof. intros [|[|[|[|[|i]]]]];easy. Qed.
Lemma only_blank v : length v=4 -> wt v=0 -> v=void4.
Proof.
  destruct v as [|[|] [|[|] [|[|] [|[|] [|b v]]]]];cbn;intros;easy || lia.
Qed.
Lemma priceB f :
 (forall u v,below u v -> u<>v -> B f v=1 -> D f u=1) ->
 mass 4 (B f)<=3+mass 4 (D f).
Proof.
  intro fall.
  assert (ex : forall v,B f v=1 -> D f v=0).
  { unfold B,D,block. intros v M. destruct andb eqn:E;[|easy].
    repeat rewrite andb_true_iff in E. repeat rewrite Nat.eqb_eq in E.
    destruct (Nat.leb_spec (f (zero v)+f (left v)+(f (right v)+f (top v))) 1);easy || lia. }
  assert (K : mass 4 (B f)<=6).
  { apply (middle_bound 4);[|intros;unfold B;destruct andb;lia].
    intros u v L N V. specialize (fall u v L N V).
    specialize (ex u). unfold B in *. destruct andb;lia. }
  destruct (le_dec 3 (mass 4 (D f)));[lia|].
  assert (R : forall v,length v=4 -> B f v=1 -> wt v<2).
  { intros v L U.
    pose proof (double_count 4 v L) as F.
    pose proof (singleton v) as E. rewrite L in E.
    assert (bound : 2^wt v<=mass 4 (D f)+1).
    { transitivity (mass 4 (fun x=>D f x + indicator [v] x)).
      - rewrite <-F. apply mass_le. intros x _. destruct (inclB x v) eqn:S;[|lia].
        destruct (eqM x v) as [->|ne].
        + rewrite member1 by (cbn;auto);lia.
        + rewrite (fall x v (covered _ _ S) ne U);lia.
      - rewrite plus_mass,E;lia. }
    destruct (le_dec 2 (wt v));[|lia].
    pose proof (Nat.pow_le_mono_r 2 2 (wt v) ltac:(lia) l) as h.
    change (4<=2^wt v) in h. lia. }
  destruct (Nat.eq_dec (D f void4) 1) as [Z|Z].
  - pose proof (base4 _ void4 eq_refl Z) as Y.
    assert (G : mass 4 (B f)<=mass 4 (fun v=>if wt v=?1 then 1 else 0)).
    { apply mass_le. intros v L. destruct (Nat.eq_dec (B f v) 1) as [U|U].
      - specialize (R v L U). destruct (Nat.eqb_spec (wt v) 1);[lia|].
        rewrite (only_blank _ L ltac:(lia)) in U. specialize (ex _ U);lia.
      - unfold B in *. destruct andb;lia. }
    change (mass 4 (B f)<=4) in G. lia.
  - pose proof (singleton void4) as V. change (mass 4 (indicator [void4])=1) in V.
    assert (G : mass 4 (B f)<=mass 4 (indicator [void4])).
    { apply mass_le. intros v _. destruct (eqM void4 v) as [->|ne].
      - rewrite member1 by (cbn;auto). unfold B;destruct andb;lia.
      - specialize (fall _ _ (none_lit v) ne).
        unfold B in *. destruct andb;lia. }
    lia.
Qed.

Definition limited f := forall x y z,
  below x y -> x<>y -> below y z -> y<>z -> skipn 2 y=skipn 2 z ->
  f y=1 -> f z=1 -> f x=0.
Lemma constrained p n : safe n p -> reads 2 p -> limited (indicator (rows n p)).
Proof.
  intros G R x y z XY N YZ M E Y Z.
  apply member0. intro X. apply lit in Y,Z.
  destruct (bridge _ _ _ _ G X Y XY N) as [F _].
  destruct (bridge _ _ _ _ G Y Z YZ M) as [_ T]. rewrite (R y z E) in F;congruence.
Qed.
Lemma first_row f : limited f -> (forall x,f x<=1) -> thin (A f).
Proof.
  intros G S u v I ne H. unfold A in *. destruct andb eqn:T;[|easy].
  rewrite andb_true_iff,Nat.leb_le,Nat.eqb_eq in T. destruct T as [V W].
  unfold block in W.
  assert (M : f (zero u)=0).
  { assert (L : below (zero u) (zero v)) by (apply prefix;[easy|apply prefix;easy]).
    assert (N : zero u<>zero v) by (unfold zero;congruence).
    pose proof (S (left v)). pose proof (S (right v)). pose proof (S (top v)).
    destruct (Nat.eq_dec (f (left v)) 1) as [J|J].
    - exact (G _ _ (left v) L N ltac:(apply prefix;[easy|apply prefix;[easy|unfold below;auto]]) ltac:(discriminate) eq_refl V J).
    - destruct (Nat.eq_dec (f (right v)) 1) as [K|K].
      + exact (G _ _ (right v) L N ltac:(apply prefix;[easy|apply prefix;[easy|unfold below;auto]]) ltac:(discriminate) eq_refl V K).
      + assert (U : f (top v)=1) by lia. exact (G _ _ (top v) L N ltac:(apply prefix;[easy|apply prefix;[easy|unfold below;auto]]) ltac:(discriminate) eq_refl V U). }
  rewrite M;easy.
Qed.

Lemma second_row f : limited f -> (forall x,f x<=1) ->
  forall u v,below u v -> u<>v -> B f v=1 -> D f u=1.
Proof.
  intros G S u v I ne H. unfold B in H. destruct andb eqn:T;[|easy].
  repeat rewrite andb_true_iff in T. repeat rewrite Nat.eqb_eq in T.
  destruct T as [[L R] U].
  assert (P : forall x y,below x y -> x<>y -> below y (top v) -> y<>top v ->
              skipn 2 y=v -> f y=1 -> f x=0).
  { intros x y A M C F K Y. exact (G x y (top v) A M C F K Y U). }
  assert (Z : f (zero u)=0).
  { apply (P _ (left v));unfold zero,left,top;try easy;try congruence;
    (apply prefix;[easy|apply prefix;[easy|unfold below in *;auto]]). }
  assert (X : f (left u)=0).
  { apply (P _ (left v));unfold left,top;try easy;try congruence;
    (apply prefix;[easy|apply prefix;[easy|unfold below in *;auto]]). }
  assert (Y : f (right u)=0).
  { apply (P _ (right v));unfold right,top;try easy;try congruence;
    (apply prefix;[easy|apply prefix;[easy|unfold below in *;auto]]). }
  unfold D,block. rewrite Z,X,Y. cbn. specialize (S (top u)).
  destruct (Nat.leb_spec (f (top u)) 1);easy || lia.
Qed.
Lemma per_row f : (forall x,f x<=1) ->
  forall v,block f v+D f v<=2+A f v+B f v.
Proof.
  intros S v.
  pose proof (S (zero v)). pose proof (S (left v)). pose proof (S (right v)). pose proof (S (top v)).
  unfold D,A,B,block.
  destruct (f (zero v)) as [|[|i]],(f (left v)) as [|[|j]],
    (f (right v)) as [|[|k]],(f (top v)) as [|[|l]];cbn;lia.
Qed.
Theorem limit n : room n 2 -> n<=41.
Proof.
  intros [q [p [[W [_ C]] R]]]. apply necessary in C. set (f:=indicator (rows n p)).
  assert (S : forall x,f x<=1) by (apply size1).
  pose proof (constrained _ _ C R) as T. fold f in T.
  pose proof (middle_bound 4 _ (first_row _ T S) ltac:(intro v;unfold A;destruct andb;lia)) as F.
  change (mass 4 (A f)<=6) in F.
  pose proof (priceB f (second_row _ T S)) as G.
  pose proof (mass_le 4 (fun v=>block f v+D f v) (fun v=>2+A f v+B f v)
    ltac:(intros;apply per_row;easy)) as K.
  rewrite !plus_mass,constant in K. change (mass 6 f + mass 4 (D f)<=32+mass 4 (A f)+mass 4 (B f)) in K.
  assert (E : mass 6 f=n).
  { unfold f. rewrite number,count;[easy|apply distinct;easy|].
    intros x M. destruct (get _ _ _ M) as [I <-];auto. }
  lia.
Qed.

(* Hiding only the first lamp. Each visible word gives one site, plus
   at most one extra. The words giving two sites are incomparable. *)
Definition twice (f:mask->nat) v :=
  if (f (false::v)=?1) && (f (true::v)=?1) then 1 else 0.
Lemma extra n p : safe n p -> reads 1 p -> thin (twice (indicator (rows n p))).
Proof.
  intros C R. set (f:=indicator (rows n p)).
  intros u v I N V. unfold twice in *.
    destruct ((f (false::v)=?1) && (f (true::v)=?1)) eqn:V1;[|easy].
    destruct ((f (false::u)=?1) && (f (true::u)=?1)) eqn:U;[|easy]. exfalso.
    rewrite andb_true_iff,!Nat.eqb_eq in V1,U. unfold f in V1,U.
    destruct V1 as [X Y],U as [Z _]. apply lit in X,Y,Z.
    destruct (bridge _ _ _ _ C Z X ltac:(apply prefix;easy) ltac:(congruence)) as [F _].
    destruct (bridge _ _ _ _ C X Y ltac:(apply prefix;[easy|unfold below;auto]) ltac:(discriminate)) as [_ P].
    rewrite (R (false::v) (true::v) eq_refl) in F;congruence.
Qed.
Theorem five n : room n 1 -> n<=42.
Proof.
  intros [q [p [[W [_ C]] R]]]. apply necessary in C. set (f:=indicator (rows n p)).
  assert (S : forall x,f x<=1) by (apply size1).
  pose proof (extra _ _ C R) as T. fold f in T.
  pose proof (middle_bound 5 _ T ltac:(intro v;unfold twice;destruct andb;lia)) as L.
  change (mass 5 (twice f)<=10) in L.
  assert (B : mass 6 f<=mass 5 (fun x=>1+twice f x)).
  { apply (mass_le 5 (fun x=>f (false::x)+f (true::x))). intros x _. pose proof (S (false::x)).
    pose proof (S (true::x)). unfold twice.
    destruct (f (true::x)) as [|[|i]],(f (false::x)) as [|[|j]];cbn;lia. }
  rewrite plus_mass,constant in B. change (mass 6 f<=32+mass 5 (twice f)) in B.
  assert (E : mass 6 f=n).
  { unfold f. rewrite number,count;[easy|apply distinct;easy|].
    intros x M. destruct (get _ _ _ M) as [I <-];auto. }
  lia.
Qed.

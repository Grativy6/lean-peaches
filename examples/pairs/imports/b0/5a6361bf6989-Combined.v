(* Two final probes and five visible early lamps have to work on
   the same design. Each bound separately would allow 42. *)
From Stdlib Require Import List Arith Lia Bool PeanoNat.
Require Import VoteOverlap Paths Middle LampDesk OneWire PriceFour.
Import ListNotations.

Definition together n h q := exists p,valid n 6 q p /\ reads h p.
Definition base (v:mask) := if wt v=?0 then 0 else 1.

Lemma slice n p a l c b :
  safe n p -> (forall x,pick p x<2) -> chain 5 a l c ->
  run l (fun i=>indicator (rows n p) (b::c i))<=3.
Proof.
  intros G M [_ [W T]]. apply separate with (paint:=fun i=>paint n p 2 (b::c i)).
  - intros;apply size1.
  - intros i _ _. specialize (M (b::c i)). unfold paint. destruct ask;lia.
  - intros i j I J X Y. apply lit in X,Y. apply lower_color;try easy.
    + apply prefix;[easy|apply T;lia].
    + intro E. injection E as E.
      pose proof (W i ltac:(lia)) as H. rewrite E in H. specialize (W j J);lia.
Qed.

Lemma pair_price f a l c :
   (forall x,f x<=1) -> thin (twice f) -> chain 5 a l c ->
   run l (fun i=>f (false::c i)+f (true::c i))<=l+1.
Proof.
  intros S T [_ [W L]].
  transitivity (run l (fun i=>1+twice f (c i))).
  - apply increase. intros i _. pose proof (S (false::c i)). pose proof (S (true::c i)).
    unfold twice. destruct (f (true::c i)) as [|[|s]],(f (false::c i)) as [|[|j]];cbn;lia.
  - rewrite run_plus. apply Nat.add_le_mono;[apply unitSum;easy|].
    apply separate with (paint:=fun _=>0);[intros;unfold twice;destruct andb;lia|intros;lia|].
    intros i j I J U V. exfalso.
    assert (N : c i<>c j).
    { intro h. pose proof (W i ltac:(lia)) as P. rewrite h in P. specialize (W j J);lia. }
    pose proof (T _ _ (L i j ltac:(lia) J) N V);lia.
Qed.

Theorem budget n : together n 1 2 -> n<=41.
Proof.
  intros [p [[W [L C]] R]]. apply necessary in C. set (f:=indicator (rows n p)).
  assert (E : mass 6 f=n).
  { unfold f. rewrite number,count;[easy|apply distinct;easy|].
    intros x M. destruct (get _ _ _ M) as [I <-];auto. }
  rewrite <-E.
  change (mass 5 (fun x=>f (false::x)+f (true::x))<=mass 5 (fun x=>base x+light 5 0 x)).
  apply compare_cube. intros a l c H.
  destruct (Nat.eq_dec l 0) as [->|N];[easy|].
  pose proof H as [D [F T]].
  rewrite run_plus,run_plus.
  assert (Y : 1<=run l (fun i=>light 5 0 (c i))).
  { apply segment with (b:=3-a);[lia|].
    intros i I. specialize (F i ltac:(lia)). rewrite active;[easy|].
    unfold layer;change (3<=wt (c i)<=3);lia. }
  assert (Z : Nat.min 5 l<=run l (fun i=>base (c i))).
  { apply segment with (b:=l-5);[lia|].
    intros i I. specialize (F i ltac:(lia)). unfold base.
    destruct (Nat.eqb_spec (wt (c i)) 0);easy || lia. }
  pose proof (slice n p a l c false C L H) as Q.
  pose proof (slice n p a l c true C L H) as P.
  pose proof (pair_price _ _ _ _ (size1 _) (extra n p C R) H) as A.
  rewrite run_plus in A. fold f in A,Q,P. lia.
Qed.

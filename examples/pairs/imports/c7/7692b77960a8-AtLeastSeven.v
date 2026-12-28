(* The radius-two observation needs a complete frame of seven labels. *)
From Stdlib Require Import List Arith Lia Bool.
Require Import Readers Neighbour VisibleRows FixedObserver.
Import ListNotations.
Section Seven.
Variable L : Labels.
Implicit Types (g h:Graph L) (o a b c z x y:V L).

Lemma sole x (xs:list (V L)) : length xs=1 -> In x xs -> xs=[x].
Proof. destruct xs as [|a [|b ys]];cbn;intros;intuition congruence. Qed.

Lemma missing_pair g h o :
   same L g h o -> leaf L g=false -> leaf L h=true ->
   exists x y,x<>y /\ 2<dist L g o x /\ 2<dist L g o y.
Proof.
  intros E G H. destruct (one_leaf L h H) as [x X].
  pose proof (at_least L g x G) as A.
  assert (U:exists y, adj L g x y=true /\ adj L h x y=false).
  { destruct (existsb (fun y=>negb (adj L h x y)) (near L g x)) eqn:B.
    - apply existsb_exists in B as [y [R W]];exists y;now rewrite <-step,<-negb_true_iff.
    - assert (F:incl (near L g x) (near L h x)).
      { intros y Y;apply step. destruct (adj L h x y) eqn:T;[reflexivity|].
        assert (R:existsb (fun z=>negb (adj L h x z)) (near L g x)=true).
        { apply existsb_exists;exists y;now rewrite T. } congruence. }
      pose proof (NoDup_incl_length (unique L g x) F);unfold deg in *;lia. }
  destruct U as [y [R W]]. exists x,y. split;[intro;subst;rewrite simple in R;discriminate|].
  split.
  - destruct (le_lt_dec (dist L g o x) 2) as [D|D];[|exact D].
    rewrite (visible_edge _ _ _ _ x y E D) in R;congruence.
  - destruct (le_lt_dec (dist L g o y) 2) as [D|D];[|exact D].
    rewrite (sym _ g), (visible_edge _ _ _ _ y x E D), (sym _ h) in R;congruence.
Qed.

Record Frame g o a b c z x y : Prop := {
  yes : qualifies L g o;
  triple : forall v, adj L g o v=true <-> In v [a;b;c];
  different : NoDup [o;a;b;c;z;x;y];
  second : dist L g o z=2;
  outer1 : 2<dist L g o x;
  outer2 : 2<dist L g o y;
  arm : adj L g a z=true
}.

Lemma three g o a : deg L g o=3 -> adj L g o a=true ->
 exists b c, NoDup [a;b;c] /\ forall v,adj L g o v=true <-> In v [a;b;c].
Proof.
  unfold deg. intro D. rewrite <-step. pose proof (unique L g o) as K.
  destruct (near L g o) as [|u [|v [|w [|t xs]]]] eqn:P;cbn in D;try lia.
  intro A. assert (T:forall r,adj L g o r=true <-> In r [u;v;w]).
  { intro r;now rewrite <-step,P. }
  rewrite !NoDup_cons_iff in K. cbn [In] in K,A.
  destruct A as [<-|[<-|[<-|[]]]].
  - exists v,w;split;[now rewrite !NoDup_cons_iff;cbn|assumption].
  - exists u,w;split.
    + rewrite !NoDup_cons_iff;cbn;intuition congruence.
    + intro r;rewrite T;cbn;tauto.
  - exists u,v;split.
    + rewrite !NoDup_cons_iff;cbn;intuition congruence.
    + intro r;rewrite T;cbn;tauto.
Qed.

Lemma obtain_frame g : acts L g -> leaf L g=false ->
  exists o a b c z x y, Frame g o a b c z x y.
Proof.
  intros [h R] G.
  assert (H:leaf L h=true).
  { pose proof (opposite L g h R);destruct (leaf L h);congruence. }
  destruct R as [o [E W]]. change (same L g h o) in E.
  change (want L g o<>want L h o) in W.
  destruct (tested L g h o E W) as [D [Q _]].
  destruct (missing_pair _ _ _ E G H) as [x [y [N [X Y]]]].
  destruct (second_ring L g o x ltac:(lia)) as [z Z].
  assert (I:z<>o) by (intro;subst;rewrite self in Z;lia).
  destruct (down L g o z I) as [a [A U]].
  destruct (three g o a D ltac:(apply first_ring;lia)) as [b [c [P T]]].
  assert (B:dist L g o b=1) by (rewrite <-first_ring,T;cbn;tauto).
  assert (C:dist L g o c=1) by (rewrite <-first_ring,T;cbn;tauto).
  exists o,a,b,c,z,x,y. constructor;try assumption.
  pose proof (self L g o).
  rewrite !NoDup_cons_iff in P. repeat rewrite NoDup_cons_iff. cbn [In] in P|-*.
  repeat split;try constructor;intuition (subst;try congruence;lia).
Qed.

Lemma enough_labels g : acts L g -> 7<=length (names L).
Proof.
  assert (A:forall u,acts L u -> leaf L u=false -> 7<=length (names L)).
  { intros u T G. destruct (obtain_frame u T G) as [o [a [b [c [z [x [y F]]]]]]].
    apply (NoDup_incl_length (different _ _ _ _ _ _ _ _ F)). intros v _;apply every. }
  intro U. destruct (leaf L g) eqn:B;[|now apply (A g)].
  destruct U as [h E]. apply (A h).
  - exists g. destruct E as [o [R S]];exists o;split;congruence.
  - pose proof (opposite L g h E). destruct (leaf L h);congruence.
Qed.
End Seven.

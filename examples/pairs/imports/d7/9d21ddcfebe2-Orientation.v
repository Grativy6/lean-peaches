(* A convention is recorded relative to the leaf flag. The orientation
   must be constant on conflicts and under allowed changes of names. *)
From Stdlib Require Import Bool Arith Lia.
Require Import Readers Neighbour VisibleRows FixedObserver AtLeastSeven Names SevenRoles.
Section Choice.
Variable L:Labels.
Implicit Types (g h:Graph L) (b:code (problem L 2)).

Lemma back g h : clash L g h -> clash L h g.
Proof. intros [o [U V]];exists o;split;congruence. Qed.
Definition sign b g := xorb (leaf L g) (b g).
Lemma flip b g h : valid L b -> clash L g h ->
   sign b g=sign b h.
Proof.
  intros [T _] E. apply proper_iff in T. specialize (T _ _ E).
  pose proof (opposite _ _ _ E) as O.
  unfold sign;destruct (leaf L g),(leaf L h),(b g),(b h);cbn;congruence.
Qed.
Lemma companion b g u : valid L b -> acts L g ->
   exists h,acts L h /\ leaf L h=u /\ sign b h=sign b g.
Proof.
  intros T A. destruct (Bool.bool_dec (leaf L g) u) as [B|B].
  - exists g;auto.
  - destruct A as [h E]. exists h;split;[exists g;apply back,E|].
    split;[|symmetry;exact (flip _ _ _ T E)].
    pose proof (opposite _ _ _ E). destruct u,(leaf L g),(leaf L h);congruence.
Qed.
Theorem rigid b g h : length (names L)<=7 -> valid L b -> acts L g -> acts L h ->
   sign b g=sign b h.
Proof.
  intros N T A B.
  destruct (companion b g false T A) as [x [X [M I]]].
  destruct (companion b h false T B) as [y [Y [R J]]].
  rewrite <-I,<-J. unfold sign. rewrite M,R,((proj2 T) _ _ (unique_high _ _ _ N X Y M R));easy.
Qed.
Theorem no_two : free L -> 8<=length (names L).
Proof.
  intros [g [h [G [H F]]]].
  destruct (le_lt_dec (length (names L)) 7) as [T|T];[|lia].
  destruct (F (leaf L g) (negb (leaf L h))) as [b [B [X Y]]].
  pose proof (rigid _ _ _ T B G H) as E.
  unfold sign in E. rewrite X,Y in E.
  destruct (leaf L g),(leaf L h);discriminate.
Qed.
Theorem no_four : all_four L -> 8<=length (names L).
Proof.
  intros [b [B R]].
  destruct (le_lt_dec (length (names L)) 7) as [T|T];[|lia].
  destruct (R true true) as [g [G [U V]]], (R true false) as [h [H [M N]]].
  pose proof (rigid _ _ _ T B G H) as E.
  unfold sign in E;rewrite U,V,M,N in E;discriminate.
Qed.
Theorem no_edge : active_pair L -> 7<=length (names L).
Proof. intros [g G];exact (enough_labels _ _ G). Qed.
Theorem freedom_gives_all : free L -> all_four L.
Proof.
  intros [g [h [G [H F]]]].
  destruct (F (leaf L g) (negb (leaf L h))) as [b [T [U V]]].
  exists b;split;[exact T|]. intros a c.
  destruct (Bool.bool_dec a c) as [->|P].
  - destruct (companion _ _ c T G) as [x [X [S Q]]].
    exists x;split;[exact X|]. split;[exact S|]. unfold sign in Q;rewrite U,S in Q.
    destruct c,(b x),(leaf L g);cbn in Q;congruence.
  - destruct (companion _ _ a T H) as [x [X [S Q]]].
    exists x;split;[exact X|]. split;[exact S|]. unfold sign in Q;rewrite V,S in Q.
    destruct a,c,(b x),(leaf L h);cbn in Q;congruence.
Qed.
End Choice.

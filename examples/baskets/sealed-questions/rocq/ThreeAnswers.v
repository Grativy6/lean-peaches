From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import ColorCover Panel Barriers.
Import ListNotations.
Open Scope N_scope.


Definition Link := (N*N)%type.
Definition Triangle := (Link*(Link*Link))%type.
Definition validPair (m:N) (p:Link) :=
  ((N.ltb (fst p) 120 && N.ltb (snd p) 120) && negb (N.eqb (Panel.head (fst p)) (Panel.head (snd p)))) &&
  (N.eqb (see (fst p) 0) (see (snd p) 0) &&
    (N.testbit m (see (fst p) 1) && N.testbit m (see (snd p) 1))).
Definition valid (m l:N) (t:Triangle) :=
  let a:=fst t in let b:=fst (snd t) in let c:=snd (snd t) in
  (validPair m a && (validPair m b && validPair m c)) &&
  (N.eqb (see (snd a) l) (see (fst b) l) &&
   (N.eqb (see (snd b) l) (see (fst c) l) && N.eqb (see (snd c) l) (see (fst a) l))).
Definition joined (k x y:N) (p:Link) :=
  (N.testbit x (see (fst p) k) && N.testbit x (see (snd p) k)) ||
  (N.testbit y (see (fst p) k) && N.testbit y (see (snd p) k)).
Definition together (k x y:N) (t:Triangle) :=
  joined k x y (fst t) && (joined k x y (fst (snd t)) && joined k x y (snd (snd t))).
Fixpoint covers (k:N) (ts:list Triangle) (es:list N) (x y:N) {struct es} : bool :=
  if existsb (together k x y) ts then true else
  match es with
  | []=>false
  | e::rest=>covers k ts rest (N.lor x (2^e)) y && covers k ts rest x (N.lor y (2^e))
  end.

Theorem coloring_law (k:N) (ts:list Triangle) (g:N->bool)
    (ok:covers k ts ten 0 0=true) :
    exists t,In t ts /\ exists x y,Mono g x false /\ Mono g y true /\ together k x y t=true.
Proof.
  assert (aux:forall es x y,Mono g x false -> Mono g y true ->
    covers k ts es x y=true ->
    exists t,In t ts /\ exists x y,Mono g x false /\ Mono g y true /\ together k x y t=true).
  { induction es as [|e es ih];intros x y a b p;cbn [covers] in p;
      destruct (existsb (together k x y) ts) eqn:q;try discriminate.
    all:try (apply existsb_exists in q;destruct q as [t [i v]];exists t;split;
      [exact i|exists x,y;auto]).
    apply andb_true_iff in p. destruct (g e) eqn:d.
    - exact (ih _ _ a (up_law b d) (proj2 p)).
    - exact (ih _ _ (up_law a d) b (proj1 p)). }
  apply (aux ten 0 0);try assumption;intros i h;rewrite N.bits_0 in h;discriminate.
Qed.

Definition Separates (k l:N) (f g h:N->bool) :=
  forall i j,i<120 -> j<120 -> see i 0=see j 0 ->
   f (see i 1)=f (see j 1) -> g (see i k)=g (see j k) -> h (see i l)=h (see j l) ->
   Panel.head i=Panel.head j.
Local Opaque see Panel.head.
Theorem triangle_law (m k l:N) (ts:list Triangle) (f g h:N->bool)
    (b:bool) (a:Mono f m b)
    (p:forallb (valid m l) ts=true) (q:covers k ts ten 0 0=true) : ~Separates k l f g h.
Proof.
  intros sep.
  destruct (coloring_law _ _ g q) as [t [it [x [y [lo [hi j]]]]]].
  assert (test:forall r, validPair m r=true -> joined k x y r=true ->
      h (see (fst r) l)<>h (see (snd r) l)).
  { intros r v e he. unfold validPair in v. repeat rewrite andb_true_iff in v.
    destruct v as [[[i0 i1] ne] [eq [a1 a2]]].
    apply N.ltb_lt in i0,i1. apply negb_true_iff in ne. apply N.eqb_neq in ne.
    apply N.eqb_eq in eq. apply ne.
    refine (sep _ _ i0 i1 eq (eq_trans (a _ a1) (eq_sym (a _ a2))) _ he).
    unfold joined in e. rewrite orb_true_iff,!andb_true_iff in e.
    destruct e as [[u v]|[u v]].
    - exact (eq_trans (lo _ u) (eq_sym (lo _ v))).
    - exact (eq_trans (hi _ u) (eq_sym (hi _ v))). }
  pose proof (proj1 (forallb_forall _ _) p t it) as v.
  unfold valid in v. cbv zeta in v. unfold together in j.
  repeat rewrite andb_true_iff in v. repeat rewrite andb_true_iff in j. repeat rewrite N.eqb_eq in v.
  destruct v as [[p1 [p2 p3]] [e [d z]]]. destruct j as [j1 [j2 j3]].
  pose proof (test _ p1 j1) as ab. pose proof (test _ p2 j2) as bc.
  pose proof (test _ p3 j3) as ca. rewrite e in ab. rewrite d in bc. rewrite z in ca.
  destruct (h (see (fst (fst t)) l)),(h (see (fst (fst (snd t))) l)),(h (see (fst (snd (snd t))) l));congruence.
Qed.

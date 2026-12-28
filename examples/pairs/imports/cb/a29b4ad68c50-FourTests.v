(* No assumptions on the proposed short multiplier u. The equality of
   polynomial remainders certifies that the displayed list is exhaustive. *)
From Stdlib Require Import List ZArith Lia Bool Zmod.ZmodDef Zmod.ZmodBase Zmod.ZmodInv.
Require Import PolynomialRows RowPolys.
Open Scope Z_scope.
Import ListNotations.

Fixpoint tests (n:nat) p :=
  match n with O=>true | S j=>
   negb (p mod (Z.of_nat n+1) =? 0) && tests j p end.
Lemma tested n p : tests n p = true ->
  forall x, 1<x<=Z.of_nat n+1 -> ~(x|p).
Proof.
  induction n;[intros H x R;lia|].
  cbn [tests]. rewrite Bool.andb_true_iff,Bool.negb_true_iff,Z.eqb_neq.
  intros [A B] x X D.
  destruct (Z.eq_dec x (Z.of_nat (S n)+1)) as [->|N];[apply A;now apply Z.mod0_divide|].
  apply (IHn B x);auto;lia.
Qed.
Lemma small_prime n p : 1<p -> p<(Z.of_nat n+2)^2 -> tests n p=true -> Z.prime p.
Proof.
  intros P Q H;split;[exact P|]. intros x X [y Y].
  assert (B:1<y) by nia. destruct (Z_le_gt_dec x (Z.of_nat n+1)).
  - apply (tested n p H x);[lia|exists y;assumption].
  - apply (tested n p H y);[nia|exists x;nia].
Qed.

Definition square p t f := fold24 p t (mul f f).
Fixpoint xp p t (j:BinNums.positive) : list Z :=
  match j with
  | xH => [0;1]
  | xO i => square p t (xp p t i)
  | xI i => fold24 p t (0::square p t (xp p t i))
  end.

Lemma square_at p t x f a :
  p<>0 -> (p|poly 24 x-t) -> (p | val x f-a) ->
  (p | val x (square p t f)-a*a).
Proof.
  intros P T [v V]. destruct (fold_at p t (mul f f) x P T) as [w W].
  rewrite mul_at in W. unfold square. exists (v*(val x f+a)-w).
  replace ((v*(val x f+a)-w)*p) with (v*p*(val x f+a)-w*p) by ring.
  rewrite <-V,<-W;ring.
Qed.
Local Opaque fold24 square drop24.
Lemma xp_at p t x j :
  p<>0 -> (p|poly 24 x-t) ->
  (p | val x (xp p t j)-x^Z.pos j).
Proof.
  intros P T. induction j as [i I|i I|].
  - cbn [xp]. replace (Z.pos (xI i)) with (1+(Z.pos i+Z.pos i)) by lia.
    rewrite !Z.pow_add_r,Z.pow_1_r by lia.
    destruct (square_at _ _ _ _ _ P T I) as [v V].
    destruct (fold_at p t (0::square p t (xp p t i)) x P T) as [w W].
    cbn [val] in W. exists (x*v-w).
    replace ((x*v-w)*p) with (x*(v*p)-w*p) by ring.
    rewrite <-V,<-W. generalize (val x (fold24 p t (0 :: square p t (xp p t i)))).
    generalize (val x (square p t (xp p t i))) (x^Z.pos i). intros. ring.
  - cbn [xp]. replace (Z.pos (xO i)) with (Z.pos i+Z.pos i) by lia.
    rewrite Z.pow_add_r by lia. apply square_at;assumption.
  - change (p | 0+x*(1+x*0)-x^1). ring_simplify;apply Z.divide_0_r.
Qed.

Lemma fermat x p : Z.prime p -> (p | x^p-x).
Proof.
  intro P. pose proof (Zmod.fermat (Zmod.of_Z p x) P) as F.
  rewrite <-Zmod.of_Z_pow,Zmod.of_Z_inj in F by (destruct P;lia).
  assert (N:p<>0) by (destruct P;lia).
  rewrite !Z.mod_eq in F by exact N. exists (x^p/p-x/p).
  rewrite Z.mul_sub_distr_r;lia.
Qed.
Fixpoint roots (rs:list Z) :=
  match rs with []=>[1] | a::w=>mul [-a;1] (roots w) end.
Definition onList p rs x := exists a,In a rs /\ (p | x-a).
Lemma roots_at x p rs : Z.prime p ->
    (p | val x (roots rs)) -> onList p rs x.
Proof.
  intros P. induction rs as [|a rs IH].
  - cbn [roots val]. replace (1+x*0) with 1 by ring.
    intro H. destruct (Z.divide_1_r p H);destruct P;lia.
  - cbn [roots]. rewrite mul_at. cbn [val].
    replace (-a+x*(1+x*0)) with (x-a) by ring.
    rewrite (Z.divide_prime_mul _ _ _ P).
    intros [H|H];[exists a;split;auto;now left|].
    destruct (IH H) as [b [B D]]. exists b;split;auto;now right.
Qed.

Definition check p t rs u :=
  let diff:= add (xp p t (Z.to_pos p)) [0;-1] in
  forallb (fun a=>a=?0) (fold24 p t (add (mul u diff) (scale (-1) (roots rs)))).

Lemma val_zero x l : forallb (fun a=>a=?0) l=true -> val x l=0.
Proof.
  induction l;[reflexivity|]. cbn [forallb val].
  rewrite Bool.andb_true_iff,Z.eqb_eq. intros [-> H].
  rewrite (IHl H). ring.
Qed.
Theorem listed p t x rs u : Z.prime p -> check p t rs u=true ->
   (p | poly 24 x - t) -> onList p rs x.
Proof.
  intros P K T. apply roots_at;[exact P|].
  assert (N:p<>0) by (destruct P;lia).
  destruct (xp_at p t x (Z.to_pos p) N T) as [v V].
  rewrite Z2Pos.id in V by (destruct P;lia).
  destruct (fermat x p P) as [w W].
  unfold check in K. apply (val_zero x) in K.
  destruct (fold_at p t
    (add (mul u (add (xp p t (Z.to_pos p)) [0;-1])) (scale (-1) (roots rs))) x N T) as [i I].
  rewrite K,add_at,mul_at,scale_at,add_at in I. cbn [val] in I.
  exists (val x u*(v+w)-i).
  replace ((val x u*(v+w)-i)*p) with (val x u*(v*p+w*p)-i*p) by ring.
  rewrite <-I,<-V,<-W.
  generalize (val x (roots rs)) (val x (xp p t (Z.to_pos p))) (val x u) (x^p). intros. ring.
Qed.

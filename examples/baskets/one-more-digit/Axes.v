From Stdlib Require Import ZArith Reals Lra Lia Bool List.
Require Import Guard Sweep BandCases Tilt Limit Agreement Decisions Windows.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Inside := (inside R Rle IZR).
Local Abbreviation Fits := (inBand R Rle IZR).
Local Abbreviation Locus := (Guard.Certified R 0 Rplus Rmult Rminus Rlt).
Local Abbreviation turn := (Guard.turn R Rmult Rminus).
Local Abbreviation lead := (Guard.lead R Rmult Rminus).
Open Scope Z_scope.



Open Scope R_scope.
Local Abbreviation eval := (evalQ R Rplus Rmult).
Local Abbreviation step := (diff R Rminus).
Local Abbreviation discr := (deltaQ R Rplus Rmult Rminus).
Local Abbreviation det := (detQ R Rplus Rmult Rminus).

Theorem evaluate_law (a b c d e:K) (p q:XY K) :
  eval a b c d e (step (shift p) (shift q)) =
  eval (a+b+c) (20*b+40*c) (400*c) (d+e) (20*e) (step p q).
Proof. unfold evalQ,diff,shift,pair,dx,dy,x,y. cbn [fst snd]. ring. Qed.

Theorem signs_transfer (a b c d e:K) :
  discr (a+b+c) (20*b+40*c) (400*c) = 400 * discr a b c /\
  det (a+b+c) (20*b+40*c) (400*c) (d+e) (20*e) = 400 * det a b c d e.
Proof. unfold deltaQ,detQ. split;ring. Qed.

Theorem inject_law (a b c d e:K) :
  400*(a+b+c)-20*(20*b+40*c)+400*c=400*a /\
  20*(20*b+40*c)-2*(400*c)=400*b /\
  20*(d+e)-20*e=20*d.
Proof. repeat split;ring. Qed.

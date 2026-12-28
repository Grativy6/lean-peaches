(* An ordinary Z coefficient model of the interpolating polynomial.
   The index of the last coefficient of minimum order is its degree
   after division by the common power of two and reduction mod 2. *)
From Stdlib Require Import ZArith Arith Lia List Ring.
Require Import PolynomialRows SplitRows Segment RawPrefix LowTape.
Open Scope Z_scope.

Definition coeffs := nat -> Z.
Definition first (j:nat) := match j with O=>1 | _=>0 end.
Definition prev (f:coeffs) (j:nat) := match j with O=>0 | S i=>f i end.
Definition line (x:Z) (d:nat) (f:coeffs) (j:nat) := x*f j+bits d*prev f j.
Definition plus (f:coeffs) (r:Z) (g:coeffs) (j:nat) := f j+r*g j.
Definition W b i := phase i * bits i * (falling i b / fact i).
Lemma W_ok k i : W (Z.of_nat k) i=weight k i.
Proof.
  unfold W,weight. rewrite fall_eq,(Z.mul_comm (fact i)),Z.div_mul by apply nz_fac. easy.
Qed.
Fixpoint base a d n : coeffs :=
  match n with
  | O=>first
  | S i=>line (a-Z.of_nat i) d (base a d i)
  end.
Fixpoint piece b a d n : coeffs :=
  match n with
  | O=>first
  | S i=>plus (line (a-Z.of_nat (S i)) d (piece b a d i)) (W b (S i)) (base a d (S i))
  end.
Definition full k a d := piece (Z.of_nat k) a d k.

Definition tail (f:coeffs) (i:nat) := f (S i).
Fixpoint eval (n:nat) (f:coeffs) (t:Z) :=
   match n with O=>0 | S j=>f O + t*eval j (tail f) t end.
Definition finite n f := forall i,(n<=i)%nat -> f i=0.
Lemma trim n f t : finite n f -> eval (S n) f t=eval n f t.
Proof.
  revert f. induction n;intros f E.
  - cbn [eval]. rewrite E by lia. ring.
  - change (f O+t*eval (S n) (tail f) t=f O+t*eval n (tail f) t).
    rewrite IHn;[easy|intros i I;apply E;lia].
Qed.
Lemma eval_plus n f g r t :
  eval n (plus f r g) t=eval n f t+r*eval n g t.
Proof.
  revert f g. induction n;intros f g;[cbn;ring|].
  change (plus f r g O+t*eval n (plus (tail f) r (tail g)) t=
           f O+t*eval n (tail f) t+r*(g O+t*eval n (tail g) t)).
  rewrite IHn. unfold plus at 1. ring.
Qed.
Lemma eval_line n f x d t : finite n f ->
  eval (S n) (line x d f) t=(x+bits d*t)*eval n f t.
Proof.
  intro F.
  assert (D:forall n (f g:coeffs), eval n (fun i=>x*f i+bits d*g i) t=
      x*eval n f t+bits d*eval n g t).
  { clear F. intros m. induction m;intros h g;[cbn;ring|].
    change (x*h O+bits d*g O+t*eval m (fun i=>x*tail h i+bits d*tail g i) t=
      x*(h O+t*eval m (tail h) t)+bits d*(g O+t*eval m (tail g) t)).
    rewrite IHm. ring. }
  unfold line. rewrite D,trim by exact F.
  change (x*eval n f t+bits d*(0+t*eval n f t)=(x+bits d*t)*eval n f t). ring.
Qed.
Lemma finite_line n f x d : finite n f -> finite (S n) (line x d f).
Proof.
  intros F [|i] I;[lia|]. unfold line. cbn [prev]. rewrite !F by lia. ring.
Qed.
Lemma base_ok a d n t :
   finite (S n) (base a d n) /\ eval (S n) (base a d n) t=falling n (a+bits d*t).
Proof.
  induction n.
  - split;[intros [|i] I;[lia|easy]|cbn [eval base first falling];ring].
  - destruct IHn as [E H]. split;[now apply finite_line|].
    cbn [base falling]. rewrite eval_line,H by easy. ring.
Qed.
Lemma piece_ok k a d n t :
   finite (S n) (piece (Z.of_nat k) a d n) /\
   eval (S n) (piece (Z.of_nat k) a d n) t=prefix k n (a+bits d*t).
Proof.
  induction n.
  - split;[intros [|i] I;[lia|easy]|cbn [eval piece first prefix];ring].
  - destruct IHn as [E H], (base_ok a d (S n) t) as [B Y]. split.
    + intros i I. cbn [piece]. unfold plus. rewrite B,(finite_line _ _ _ _ E) by lia. ring.
    + cbn [piece prefix]. rewrite eval_plus,eval_line,H,Y,W_ok by easy. ring.
Qed.
Theorem represents k a d t : eval (S k) (full k a d) t=phase k*poly k (a+bits d*t).
Proof. unfold full. rewrite (proj2 (piece_ok k a d k t)),top. easy. Qed.

(* Fourth column for the opening move. Beyond that move the general
   coefficient bound already supplies the required two spare bits. *)
From Stdlib Require Import Arith ZArith Lia Ring.
Require Import PolynomialRows SplitRows Segment RawPrefix LowTape
   ForkModel CheckFork FixedCosts SlopeBudget.
Open Scope Z_scope.

Definition quad := (Z*Z*Z*Z)%type.
Definition heads (f:coeffs) : quad := (f 0%nat,f 1%nat,f 2%nat,f 3%nat).
Definition grow (x s:Z) (p:quad) :=
  let '(a,b,c,d):=p in (x*a,x*b+s*a,x*c+s*b,x*d+s*c).
Definition plus4 (p:quad) r (q:quad) :=
  let '(a,b,c,d):=p in let '(e,f,g,h):=q in (a+r*e,b+r*f,c+r*g,d+r*h).
Definition times r (p:quad) := let '(a,b,c,d):=p in (r*a,r*b,r*c,r*d).
Lemma linear x d f : heads (line x d f)=grow x (bits d) (heads f).
Proof. unfold heads,line,grow;cbn [prev]. rewrite Z.mul_0_r,Z.add_0_r;easy. Qed.
Lemma combine f g r : heads (plus f r g)=plus4 (heads f) r (heads g).
Proof. reflexivity. Qed.
Fixpoint sweep b a d n : quad*quad :=
 match n with
 | O=>((1,0,0,0),grow a (bits d) (1,0,0,0))
 | S i=>
    let '(f,g):=sweep b a d i in
    let x:=a-Z.of_nat (S i) in let w:=(-2)*(b-Z.of_nat i) in
    (plus4 (times (Z.of_nat (S i)) (grow x (bits d) f)) w g,
     times w (grow x (bits d) g))
 end.
Lemma sweep_ok k a d n :
   sweep (Z.of_nat k) a d n =
    (times (fact n) (heads (piece (Z.of_nat k) a d n)),
     times (powerW k n) (heads (base a d (S n)))).
Proof.
  induction n.
  - change (sweep (Z.of_nat k) a d 0=(times 1 (heads first),times (powerW k O)
     (heads (line (a-0) d first)))).
    replace (powerW k O) with 1 by (unfold powerW,weight;rewrite FlatRoster.left;easy).
    rewrite linear,Z.sub_0_r. cbn [sweep times grow heads first].
    repeat first [reflexivity|apply pair_equal_spec;split|ring].
  - cbn [sweep]. rewrite IHn. cbn [piece]. rewrite (showbase a d (S n)).
    rewrite combine,!linear,stepW,W_ok. pose proof (stepW k n) as T.
    unfold powerW in T |- *. cbn [fact] in T |- *.
    destruct (heads (piece (Z.of_nat k) a d n)) as [[[x y] z] u].
    destruct (heads (base a d (S n))) as [[[p q] r] t].
    cbn [times plus4 grow].
    repeat first [reflexivity|apply pair_equal_spec;split|ring].
    all:match goal with |- _ = ?s * (?u + weight ?k (S ?n) * ?v) =>
      rewrite (Z.mul_add_distr_l s u),(Z.mul_assoc s (weight k (S n))),T end;ring.
Qed.

Definition has n v x r := fits (v+rate n) (x-fact n*r).
Lemma has_ok n v x r : has n v (fact n*x) r=true -> (bits v|x-r).
Proof.
  intro E. apply (proj1 (cancel n v _)). rewrite Z.mul_sub_distr_l. now apply fits_ok.
Qed.
Definition read4 (b y c l:Z) :=
  let '(x0,x1,x2,x3):=fst (sweep b (here y) 9 137) in
  (has 137 142 x0 (bits 140*c) && has 137 143 x1 (bits 142*l) &&
   has 137 143 x2 (bits 142) && has 137 144 x3 0)%bool.
Lemma sound k y c l : read4 (Z.of_nat k) y c l=true ->
  let f:=local k y 1 in
  (bits 142|f O-bits 140*c) /\ (bits 143|f 1%nat-bits 142*l) /\
  (bits 143|f 2%nat-bits 142) /\ (bits 144|f 3%nat).
Proof.
  unfold read4. rewrite sweep_ok. unfold heads. cbn [fst times].
  rewrite !Bool.andb_true_iff. intros [[[X Y] Z0] T].
  apply has_ok in X,Y,Z0,T. rewrite Z.sub_0_r in T.
  exact (conj X (conj Y (conj Z0 T))).
Qed.

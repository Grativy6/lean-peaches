(* A finite certificate is a list of disjoint low endings.
   All decisions on large words use binary integers. *)
From Stdlib Require Import Arith Bool List ZArith Lia.
Require Import StripeCell PolynomialRows SplitRows FourSites.
Import ListNotations.
Open Scope Z_scope.

Definition contained b d e u :=
   let c:=label u in
   Nat.leb d (width c) && Nat.leb (width c) e &&
    (word c mod bits d =? Z.of_nat b).
Definition apart u v :=
   let c:=label u in let f:=label v in
   let p:=bits (Nat.min (width c) (width f)) in
   negb (word c mod p =? word f mod p).
Fixpoint disjoint (us:list Fact) :=
  match us with
  | []=>true
  | a::xs => forallb (apart a) xs && disjoint xs
  end.
Fixpoint money e (us:list Fact) :=
  match us with []=>0 | a::xs=>bits (e-width (label a)) + money e xs end.
Definition certificate b d e r s us :=
  Nat.leb d e && (Z.of_nat b <? bits d) &&
  forallb (contained b d e) us && disjoint us &&
  (Z.of_nat r * bits (e-d) <? Z.of_nat s*money e us).

Lemma coarse x i j : (i<=j)%nat -> x mod bits i=(x mod bits j) mod bits i.
Proof.
  intro L. destruct (raise_bits i j L) as [v V].
  pose proof (Z.div_mod x (bits j) (nonzero _)) as P.
  replace x with (x mod bits j+(x/bits j*v)*bits i) at 1 by
    (rewrite V in P at 1;replace (x/bits j*v*bits i) with (v*bits i*(x/bits j)) by ring;lia).
  apply Z.mod_add,nonzero.
Qed.
Lemma collision u v k : apart u v=true -> fits (label u) k -> fits (label v) k -> False.
Proof.
  unfold apart,fits. rewrite Bool.negb_true_iff,Z.eqb_neq. intros X A B.
  apply X. rewrite <-A,<-B,<- !coarse by lia. reflexivity.
Qed.
Lemma small u : check u=true -> 0<word (label u)<bits (width (label u)).
Proof.
  unfold check. rewrite !Bool.andb_true_iff,!Z.ltb_lt. tauto.
Qed.
Lemma reading_of c k : fits c k <->
   Z.of_nat (k mod 2^(width c))=word c.
Proof. rewrite Nat2Z.inj_mod,Nat2Z.inj_pow;reflexivity. Qed.
Lemma contained_ok b d e u : contained b d e u=true ->
    (d<=width (label u)<=e)%nat /\
    forall k,fits (label u) k -> (k mod 2^d=b)%nat.
Proof.
  unfold contained. rewrite !Bool.andb_true_iff,!Nat.leb_le,Z.eqb_eq.
  intros [[I J] E]. split;[lia|]. intros k K.
  apply Nat2Z.inj. rewrite Nat2Z.inj_mod,Nat2Z.inj_pow.
  change (Z.of_nat k mod bits d=Z.of_nat b). unfold fits in K.
  rewrite (coarse _ _ _ I),K;assumption.
Qed.

Open Scope nat_scope.
Fixpoint value e (us:list Fact) :=
  match us with []=>0 | a::xs=>2^(e-width (label a))+value e xs end.
Lemma total_amount e us : Z.of_nat (value e us)=money e us.
Proof.
  induction us;[reflexivity|].
  cbn [value money]. rewrite Nat2Z.inj_add,Nat2Z.inj_pow,IHus;reflexivity.
Qed.
Lemma margin b d e r s us : certificate b d e r s us=true ->
   d<=e /\ b<2^d /\ forallb (contained b d e) us=true /\ disjoint us=true /\
   r*2^(e-d) < s*value e us.
Proof.
  unfold certificate. rewrite !Bool.andb_true_iff,Nat.leb_le,!Z.ltb_lt.
  rewrite <-total_amount. unfold bits.
  replace (2^Z.of_nat d)%Z with (Z.of_nat (2^d)) by (rewrite Nat2Z.inj_pow;easy).
  replace (2^Z.of_nat (e-d))%Z with (Z.of_nat (2^(e-d))) by (rewrite Nat2Z.inj_pow;easy).
  rewrite <- !Nat2Z.inj_mul. intros [[[[A B] C] D] H]. repeat split;try assumption;lia.
Qed.

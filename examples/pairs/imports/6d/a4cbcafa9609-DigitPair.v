(* On all four extensions the constant term moves by an odd step
   modulo four. The linear and quadratic columns stay fixed modulo four. *)
From Stdlib Require Import Arith ZArith Lia Ring.
Require Import PolynomialRows SplitRows ForkModel FixedCosts SlopeBudget
   Toggle MoveTriple ReadIndex Triples.
Open Scope Z_scope.
Local Opaque local.
Definition append b s i := extension b (inputAt s) i.

Lemma pair_bit b s y : exists a, a mod 2=1 /\ forall i,
    exists u,local (append b s i) y s O-local b y s O=
       bits (orderAt s)*(a*Z.of_nat i+4*u).
Proof.
  set (e:=inputAt s).
  destruct (toggle b 1 s y e ltac:(unfold e,inputAt;lia)) as [h H].
  change (Z.of_nat 1) with 1 in H.
  assert (R:(133+e)%nat=orderAt s) by (unfold e,inputAt,orderAt;lia).
  rewrite R in H. exists (1+2*h). split.
  { rewrite (Z.mul_comm 2),Z.mod_add by lia. easy. }
  intro i. set (j:=(i mod 2)%nat). set (t:=(i/2)%nat).
  assert (D:(i=j+t*2)%nat) by (unfold j,t;pose proof (Nat.div_mod_eq i 2);lia).
  assert (I:local (extension b e j) y s O-local b y s O=
              bits (orderAt s)*((1+2*h)*Z.of_nat j)).
  { assert ((j=0)%nat \/ (j=1)%nat) by
      (unfold j;pose proof (Nat.mod_upper_bound i 2 ltac:(lia));lia).
    destruct H0 as [->| ->];[unfold extension;rewrite Nat.mul_0_l,Nat.add_0_r;change (Z.of_nat 0) with 0;ring|].
    change (Z.of_nat 1) with 1. rewrite Z.mul_1_r. exact H. }
  destruct (toggle (extension b e j) t s y (S e) ltac:(unfold e,inputAt;lia)) as [u U].
  rewrite Nat.add_succ_r,R,twice in U.
  assert (J:append b s i=extension (extension b e j) (S e) t).
  { unfold append. fold e. unfold extension. rewrite Nat.pow_succ_r'. nia. }
  exists (u-h*Z.of_nat t). rewrite J.
  replace (Z.of_nat i) with (Z.of_nat j+2*Z.of_nat t) by lia.
  replace (local (extension (extension b e j) (S e) t) y s O-local b y s O) with
      ((local (extension (extension b e j) (S e) t) y s O-local (extension b e j) y s O)+
        (local (extension b e j) y s O-local b y s O)) by ring.
  rewrite U,I. ring.
Qed.
Lemma steady b s y j i : (1<=s)%nat -> (1<=j)%nat ->
    (bits (S (S (orderAt s)))|local (append b s i) y s j-local b y s j).
Proof.
  intros S0 J. unfold append.
  eapply lower;[|exact (rest b i s y (inputAt s) j ltac:(unfold inputAt;lia))].
  unfold inputAt,orderAt;nia.
Qed.
Lemma copy b s y c l q : (1<=s)%nat ->
    state (orderAt s) (local b y s) c l q ->
    exists a,a mod 2=1 /\ forall i,exists c' l' q',
       state (orderAt s) (local (append b s i) y s) c' l' q' /\
       c' mod 4=(c+a*Z.of_nat i) mod 4 /\ l' mod 4=l mod 4 /\ q' mod 4=q mod 4.
Proof.
  intros S0 [C [L [Q [O0 H]]]].
  destruct (pair_bit b s y) as [a [P A]]. exists a. split;[auto|]. intro i.
  destruct (A i) as [u U], (steady b s y 1 i S0 ltac:(lia)) as [v V],
           (steady b s y 2 i S0 ltac:(lia)) as [w W].
  rewrite !twice in V. rewrite !twice in W.
  exists (c+a*Z.of_nat i+u*4),(l+v*4),(q+w*4).
  split.
  - unfold state. rewrite C in U. rewrite L in V. rewrite Q in W.
    repeat split;try nia.
    + replace (q+w*4) with (q+(w*2)*2) by ring. rewrite Z.mod_add;lia.
    + intros j J. pose proof (steady b s y j i S0 ltac:(lia)) as T.
      replace (local (append b s i) y s j) with
          (local (append b s i) y s j-local b y s j+local b y s j) by ring.
      apply Z.divide_add_r;[auto|auto].
  - rewrite !Z.mod_add by lia. auto.
Qed.

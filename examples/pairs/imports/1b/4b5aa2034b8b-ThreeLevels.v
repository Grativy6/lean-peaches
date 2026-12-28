From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import HeadDegree DiskBudget Selected ShortJet TwoPegs TwelveChecks QuietSpan.
Local Opaque headrow.

Definition profile (e g:nat) (p:tape) :=
   preciseOrder 281 (atC p O) /\
   (bits (e+219)|atC p 1) /\
   preciseOrder (e*2+(152+g)) (atC p 2) /\
   preciseOrder (e*3+152) (atC p 3) /\
   forall j,(3<j)%nat->(bits (S (e*3+152))|atC p j).

Lemma read_price k e g (h:prices k g) : profile e g (headrow k 138 (8+e) 145).
Proof.
  destruct h as [A B C [F [D R]]].
  pose proof (row_stepper e k 138 8 145) as eq.
  assert (pow:forall u,preciseOrder u (bits u)).
  { intro u. split;[apply Z.divide_refl|apply no_bit]. }
  unfold profile. split.
  - rewrite (eq O),Nat.mul_0_r. change (bits 0) with 1. rewrite Z.mul_1_l;exact A.
  - split.
    + rewrite (eq 1%nat),Nat.mul_1_r,concat. apply times_dvd;[apply Z.divide_refl|exact B].
    + split;[rewrite (eq 2%nat);apply exact_prod;auto|].
      split.
      * rewrite (eq 3%nat);apply exact_prod;[auto|split;[auto|exact D]].
      * intros j lt. rewrite (eq j). apply (lower _ (e*j+153)%nat);[nia|].
        rewrite concat. apply times_dvd;[apply Z.divide_refl|apply R;lia].
Qed.

Lemma front e g p (fee:profile e g p) (room:(e<=g<=5)%nat) :
    edge (e*3+152) 3 p.
Proof.
  destruct fee as [[A _] [B [[C _] [[D U] R]]]].
  split;[|auto]. intros [|[|[|[|j]]]].
  - apply (lower _ 281);[lia|assumption].
  - apply (lower _ (e+219)%nat);[lia|assumption].
  - apply (lower _ (e*2+(152+g))%nat);[lia|assumption].
  - assumption.
  - apply (lower _ (S (e*3+152)));[lia|apply R;lia].
Qed.

Lemma centre e g p (fee:profile e g p) (lo:(1<=g<e /\ g<=5)%nat)
    (room:(e*2+(152+g)<=281)%nat) : edge (e*2+(152+g)) 2 p.
Proof.
  destruct fee as [[A _] [B [[C N] [[D _] R]]]].
  assert (j:forall i,(2<i)%nat->(bits (S (e*2+(152+g)))|atC p i)).
  { intros [|[|[|[|i]]]] lt;try lia.
    - apply (lower _ (e*3+152)%nat);[lia|assumption].
    - apply (lower _ (S (e*3+152)));[lia|apply R;lia]. }
  split;[|auto]. intros [|[|[|i]]].
  - apply (lower _ 281);[lia|assumption].
  - apply (lower _ (e+219)%nat);[lia|assumption].
  - assumption.
  - apply (lower _ (S (e*2+(152+g))));[lia|apply j;lia].
Qed.

Lemma finish e g p (fee:profile e g p) (hi:(g<=5)%nat)
    (room:(281<e*2+(152+g))%nat) : edge 281 0 p.
Proof.
  destruct fee as [[A N] [B [[C _] [[D _] R]]]].
  assert (j:forall i,(0<i)%nat->(bits 282|atC p i)).
  { intros [|[|[|[|i]]]] lt;try lia.
    - apply (lower _ (e+219)%nat);[lia|assumption].
    - apply (lower _ (e*2+(152+g))%nat);[lia|assumption].
    - apply (lower _ (e*3+152)%nat);[lia|assumption].
    - apply (lower _ (S (e*3+152)));[lia|apply R;lia]. }
  split;[|auto]. intros [|i];[assumption|apply (lower _ 282);[lia|apply j;lia]].
Qed.

(* Parameters count the extra early steps and the later return depth. *)
Record anchorAt (k:nat) (b:Z) (g D:nat) := {
  money: (1<=g<=5)%nat;
  link: (2*D+g=145)%nat;
  probe: prices (Z.to_nat b) g;
  sign: 0<=b;
  parity: (bits 1|Z.of_nat k-b)
}.

Lemma on_even k (p:Z.of_nat k mod 2=0) : anchorAt k evenRef 5 70.
Proof.
  assert (u:0<=evenRef) by (vm_compute;discriminate).
  constructor;[lia|lia| |assumption|].
  - apply inspect_ok;[lia|rewrite Z2Nat.id by assumption;exact measured_even].
  - apply WordLifts.mod_equal. change (bits 1) with 2. rewrite p. reflexivity.
Qed.
Lemma on_odd k (p:Z.of_nat k mod 2=1) : anchorAt k oddRef 1 72.
Proof.
  assert (u:0<=oddRef) by (vm_compute;discriminate).
  constructor;[lia|lia| |assumption|].
  - apply inspect_ok;[lia|rewrite Z2Nat.id by assumption;exact measured_odd].
  - apply WordLifts.mod_equal. change (bits 1) with 2. rewrite p. reflexivity.
Qed.

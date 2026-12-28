(* Two congruences determine the exponent modulo q-1. Check the
   proposed power by repeated squaring in the integers. *)
From Stdlib Require Import ZArith Lia List Bool Arith.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram TwoTargets.
Local Open Scope Z_scope.

Fixpoint exp q (k:positive) :=
  match k with
  | xH=>2 mod q
  | xO j=>let y:=exp q j in (y*y) mod q
  | xI j=>let y:=exp q j in (2*((y*y) mod q)) mod q end.

Lemma square q a b (lo:1<q) : ((a mod q)*(b mod q)) mod q=(a*b) mod q.
Proof. symmetry;apply Z.mul_mod;lia. Qed.
Lemma fast q k (lo:1<q) : exp q k=2^(Z.pos k) mod q.
Proof.
  induction k as [k h|k h|].
  - cbn [exp]. rewrite h,square by lia. rewrite Z.mul_mod_idemp_r by lia.
    replace (Z.pos k~1) with (1+(Z.pos k+Z.pos k)) by lia.
    rewrite !Z.pow_add_r by lia. reflexivity.
  - cbn [exp]. rewrite h,square by lia.
    replace (Z.pos k~0) with (Z.pos k+Z.pos k) by lia.
    rewrite Z.pow_add_r by lia. reflexivity.
  - reflexivity.
Qed.

Definition test q v j label (x:positive) y :=
  (1 <? q) && (0 <? j) && (0 <? v) && (j*v =? q-1) &&
  (Z.gcd v j =? 1) && (full mod j =? 0) &&
  (Z.pos x <? q-1) && (Z.pos x mod v =? 0) && ((label-Z.pos x) mod j =? 0) &&
  (exp q (Z.to_pos (q-1)) =? 1) && (exp q x =? y).

Lemma join_two v j w (cop:Z.gcd v j=1) (a:(v|w)) (b:(j|w)) : (j*v|w).
Proof.
  destruct b as [z ->]. rewrite Z.mul_comm in a.
  destruct (Z.gauss _ _ _ a cop) as [t ->]. exists t;ring.
Qed.

Theorem value q v j label x y b (cert:test q v j label x y=true)
    (pos:0<=b) (old:b mod full=label) (part:(v|b)) : 2^b mod q=y.
Proof.
  unfold test in cert.
  rewrite !Bool.andb_true_iff,!Z.eqb_eq,!Z.ltb_lt in cert.
  destruct cert as [[[[[[[[[[lo hj] hv] jq] cop] divides] lt] xv] xj] done] price].
  apply Z.mod_divide in divides,xv,xj;try lia.
  assert (d:(j|b-label)).
  { subst label. rewrite Z.mod_eq by (unfold full;lia).
    replace (b-(b-full*(b/full))) with (full*(b/full)) by ring.
    apply Z.divide_mul_l;exact divides. }
  assert (u:(q-1|b-Z.pos x)).
  { rewrite <-jq. apply join_two;[exact cop|now apply Z.divide_sub_r|].
    replace (b-Z.pos x) with ((b-label)+(label-Z.pos x)) by ring.
    now apply Z.divide_add_r. }
  destruct u as [k e].
  assert (m:b mod (q-1)=Z.pos x).
  { replace b with (Z.pos x+k*(q-1)) by lia.
    rewrite Z_mod_plus_full,Z.mod_small by lia;reflexivity. }
  rewrite fast,Z2Pos.id in done by lia.
  rewrite (shifted q (q-1) b lo ltac:(lia) pos done),m;rewrite fast in price by lia;exact price.
Qed.

Lemma incompatible n b q v j t x y (hit:(RowScale.ways n 16=2^b)%nat)
    (old:Z.of_nat b mod full=t) (part:(v|Z.of_nat b)) (cert:test q v j t x y=true)
    (miss:val q n 16<>y) : False.
Proof.
  apply miss. unfold val;rewrite hit,Nat2Z.inj_pow.
  exact (value _ _ _ _ _ _ _ cert (Nat2Z.is_nonneg b) old part).
Qed.

Require BigPair.

Theorem omit121_11 n b (hit:(RowScale.ways n 16=2^b)%nat)
    (old:Z.of_nat b mod full=11) : ~(121|Z.of_nat b).
Proof.
  intro part. apply (incompatible n b 2179 121 18 11 605%positive 2056 hit old part).
  - vm_compute;reflexivity.
  - exact (proj1 (nowhere 2179 2056 2056 no11 n)).
Qed.

Theorem omit169_13 n b (hit:(RowScale.ways n 16=2^b)%nat)
    (old:Z.of_nat b mod full=13) : ~(169|Z.of_nat b).
Proof.
  intro part. apply (incompatible n b 15887 169 94 13 4901%positive 3668 hit old part).
  - vm_compute;reflexivity.
  - exact (proj1 (nowhere 15887 3668 3668 no13 n)).
Qed.

Theorem omit127_1 n b (hit:(RowScale.ways n 16=2^b)%nat)
    (old:Z.of_nat b mod full=1) : ~(127|Z.of_nat b).
Proof.
  intro part. apply (incompatible n b 9907 127 78 1 5461%positive 9535 hit old part).
  - vm_compute;reflexivity.
  - exact (proj1 (nowhere 9907 9535 9535 no127 n)).
Qed.

Theorem omit8191_1 n b (hit:(RowScale.ways n 16=2^b)%nat)
    (old:Z.of_nat b mod full=1) : ~(8191|Z.of_nat b).
Proof.
  intro part. apply (incompatible n b 589753 8191 72 1 450505%positive 339805 hit old part).
  - vm_compute;reflexivity.
  - exact (proj1 (nowhere 589753 339805 287908 BigPair.no8191 n)).
Qed.

Theorem omit8191_2 n b (hit:(RowScale.ways n 16=2^b)%nat)
    (old:Z.of_nat b mod full=2) : ~(8191|Z.of_nat b).
Proof.
  intro part. apply (incompatible n b 589753 8191 72 2 311258%positive 287908 hit old part).
  - vm_compute;reflexivity.
  - exact (proj2 (nowhere 589753 339805 287908 BigPair.no8191 n)).
Qed.

(* The divided difference is a polynomial in two inputs, including
   when they coincide. Its diagonal value controls the loss per branch. *)
From Stdlib Require Import ZArith Lia List.
Require Import PolynomialRows SplitRows.
Open Scope Z_scope.

Fixpoint fallDiff (k:nat) (x y:Z) : Z :=
  match k with
  | O=>0
  | S i=>(y-Z.of_nat i)*fallDiff i x y+falling i x
  end.

Fixpoint slope (k:nat) (x y:Z) : Z :=
  match k with
  | O=>0
  | S i=>fallDiff (S i) x y+Z.of_nat (S i)*slope i x y
  end.

Lemma divided k x y : falling k y-falling k x=fallDiff k x y*(y-x) /\
    poly k y-poly k x=slope k x y*(y-x).
Proof.
  induction k as [|i [hf hp]].
  - cbn [falling poly fallDiff slope];split;ring.
  - assert (step:falling (S i) y-falling (S i) x=fallDiff (S i) x y*(y-x)).
    { cbn [falling fallDiff].
      replace (falling i y) with (fallDiff i x y*(y-x)+falling i x) by lia. ring. }
    split;[exact step|].
    change (falling (S i) y+Z.of_nat (S i)*poly i y-
      (falling (S i) x+Z.of_nat (S i)*poly i x)=
      (fallDiff (S i) x y+Z.of_nat (S i)*slope i x y)*(y-x)).
    replace (poly i y) with (slope i x y*(y-x)+poly i x) by lia.
    replace (falling (S i) y) with (fallDiff (S i) x y*(y-x)+falling (S i) x) by lia. ring.
Qed.

Lemma mul_gap d a b u v (p:(d|a-b)) (q:(d|u-v)) : (d|a*u-b*v).
Proof.
  replace (a*u-b*v) with ((a-b)*u+b*(u-v)) by ring.
  apply Z.divide_add_r;[apply Z.divide_mul_l|apply Z.divide_mul_r];assumption.
Qed.

Lemma constant k d z x y (near:(d|z-x)) (also:(d|z-y)) :
   (d|fallDiff k z z-fallDiff k x y) /\ (d|slope k z z-slope k x y).
Proof.
  induction k as [|i [hf hp]].
  - cbn [fallDiff slope];split;apply Z.divide_0_r.
  - assert (step:(d|fallDiff (S i) z z-fallDiff (S i) x y)).
    { cbn [fallDiff].
      replace ((z-Z.of_nat i)*fallDiff i z z+falling i z-
            ((y-Z.of_nat i)*fallDiff i x y+falling i x))
        with (((z-Z.of_nat i)*fallDiff i z z-(y-Z.of_nat i)*fallDiff i x y)+
          (falling i z-falling i x)) by ring.
      apply Z.divide_add_r.
      - apply mul_gap;[replace (z-Z.of_nat i-(y-Z.of_nat i)) with (z-y) by ring|];assumption.
      - rewrite (proj1 (divided i x z));apply Z.divide_mul_r;exact near. }
    split;[exact step|].
    replace (slope (S i) z z-slope (S i) x y)
      with ((fallDiff (S i) z z-fallDiff (S i) x y)+
        Z.of_nat (S i)*(slope i z z-slope i x y)) by (cbn [slope];ring).
    apply Z.divide_add_r;[exact step|apply Z.divide_mul_r;exact hp].
Qed.

Theorem extra_digits k q z x y a b
    (first:(bits q|z-x)) (second:(bits q|z-y)) (loss:~(bits q|slope k z z))
    (enough:(a+q<=b)%nat) (one:(bits b|poly k x)) (two:(bits b|poly k y)) :
    (bits a|y-x).
Proof.
  assert (low:~(bits q|slope k x y)).
  { intro bad. apply loss. replace (slope k z z) with
      (slope k z z-slope k x y+slope k x y) by ring.
    apply Z.divide_add_r;[exact (proj2 (constant k _ z x y first second))|exact bad]. }
  destruct (far _ _ low) as [nz bound].
  apply (strip (slope k x y) _ a b nz ltac:(lia)).
  rewrite <- (proj2 (divided k x y)). apply Z.divide_sub_r;assumption.
Qed.

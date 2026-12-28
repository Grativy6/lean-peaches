(* The quartic gets its partner by reversing the two arguments. *)
From Stdlib Require Import ZArith Arith List Lia.
Require Import LiftBits WordRows LocalSamples LiftRoots Denominators
   IntegerForms Canonical53 Partners LocalExclusion AtLimits.
Import ListNotations.
Open Scope Z_scope.

Definition g n a := add [val quartic a/3] (times ((n-a)/3) (fall quartic a)).

Lemma g_at n a z : val (g n a) z=factor4 n a z.
Proof.
  unfold g,factor4. rewrite ev_add,ev_const,at_times,at_point,at4.
  assert (s:slope quartic a z = slope4 a z).
  { unfold quartic,slope4. cbn [slope val fold_right]. ring. }
  now rewrite s.
Qed.

Lemma times_three n a z (eq:(3|n-a)) (zero:(3|val quartic a)) :
    rel (val quartic z) (3*val (g n a) z) ((n-z)*val (fall quartic a) z).
Proof.
  unfold g. rewrite ev_add,ev_const,at_times.
  assert (p:3*(val quartic a/3)=val quartic a) by
    (apply Z.mod_divide in zero;[|lia];pose proof (Z.div_mod (val quartic a) 3 ltac:(lia));lia).
  assert (q:3*((n-a)/3)=n-a) by
    (apply Z.mod_divide in eq;[|lia];pose proof (Z.div_mod (n-a) 3 ltac:(lia));lia).
  replace (3*(val quartic a/3+(n-a)/3*val (fall quartic a) z)) with
    (val quartic a+(n-a)*val (fall quartic a) z) by nia.
  rewrite at_point. exists 1. pose proof (difference quartic a z);nia.
Qed.

Lemma partner n a e d (ne:val quartic n=3*2^e) (ad:val quartic a=3*2^d)
    (big:0<=e) (lo:0<=d) (shift:(3|n-a)) :
    pair lo4 (g n a) (g a n) (e+d).
Proof.
  apply (install lo4 _ _ (e+d) 9 ltac:(cbn;lia) ltac:(lia) ltac:(lia)). intro z.
  change (mon lo4) with quartic.
  replace (9*(val (g n a) z*val (g a n) z)) with ((3*val (g n a) z)*(3*val (g a n) z)) by ring.
  pose proof (times_three n a z shift ltac:(rewrite ad;apply Z.divide_factor_l)) as p.
  assert (rev:(3|a-n)) by (replace (a-n) with (- (n-a)) by ring;now apply Z.divide_opp_r).
  pose proof (times_three a n z rev ltac:(rewrite ne;apply Z.divide_factor_l)) as q.
  eapply step_rel;[exact (product _ _ _ _ _ p q)|].
  replace ((n-z)*val (fall quartic a) z*((a-z)*val (fall quartic n) z))
    with ((n-z)*val (fall quartic n) z*((a-z)*val (fall quartic a) z)) by ring.
  replace (9*2^(e+d)) with (val quartic n*val quartic a)
    by (rewrite ne,ad,Z.pow_add_r by lia;ring).
  apply product;apply exact_div.
Qed.

Definition terms n j :=
  match j with
  | O => g (-1) 2
  | 1%nat => g 3 0
  | 2%nat => g 4 1
  | 3%nat => g 9 0
  | 4%nat => g n (Z.of_nat (choose n 3))
  | _ => [2]
  end.

Lemma fixed n a y d (ok:pair lo4 (g n a) y d) : binary lo4 (g n a).
Proof. exists y,d;exact ok. Qed.
Lemma record n e (high:0<=e) (ne:val quartic n=3*2^e) :
    family lo4 6 (terms n).
Proof.
  intros j k. destruct j as [|[|[|[|[|j]]]]];cbn [terms].
  - apply (fixed _ _ (g 2 (-1)) 8). split;[lia|vm_compute;reflexivity].
  - apply (fixed _ _ (g 0 3) 9). split;[lia|vm_compute;reflexivity].
  - apply (fixed _ _ (g 1 4) 11). split;[lia|vm_compute;reflexivity].
  - apply (fixed _ _ (g 0 9) 14). split;[lia|vm_compute;reflexivity].
  - destruct (chosen n 3 ltac:(lia)) as [t [form _]].
    set (a:=Z.of_nat (choose n 3)).
    assert (interval:0<=a<3) by (unfold a;lia).
    assert (w:val quartic a=3*2^(a+3)).
    { destruct (Z.eq_dec a 0) as [->|u];[reflexivity|].
      destruct (Z.eq_dec a 1) as [->|r];[reflexivity|].
      replace a with 2 by lia;reflexivity. }
    exists (g a n),(e+(a+3)). apply partner;try assumption;try lia.
    exists (n/3). unfold a. lia.
  - exists [1],1. split;[lia|reflexivity].
Qed.

Lemma columns_at n z j : columns (terms n) z j = column4 n (choose n 3) z j.
Proof.
  unfold columns,column4. destruct j as [|[|[|[|[|j]]]]];cbn [terms fixed4 Nat.eqb];
    first [apply g_at|apply ev_const].
Qed.

Theorem excludes (many:collision lo4 6) n (power:highPower quartic 3 n 29) : False.
Proof.
  pose proof (unique4 _ (AtLimits.depth _ _ _ _ power ltac:(lia))) as one.
  destruct power as [e [le eq]].
  destruct (many _ (record n e ltac:(lia) eq)) as [x [y [a [b [ne all]]]]].
  apply ne. apply one;[assumption|assumption|]. intros t z pos root.
  apply (read_word _ _ _ _ _ _ a b all z root).
  intros i m. rewrite columns_at. apply identity.
Qed.

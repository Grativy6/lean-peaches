From Stdlib Require Import ZArith List Bool Lia.
Require Import LiftBits WordRows LocalSamples MoveSamples LiftRoots Denominators IntegerForms
  Canonical53 Partners ClearFactors Generators53 Decode53 LocalExclusion AtLimits
  TwoVariables Return6 SexticData.
Import ListNotations.
Open Scope Z_scope.

Lemma room : (0<length lo6)%nat.
Proof. cbn;lia. Qed.
Lemma parameters t (lo:(t<15)%nat) :
  0<=term6 t /\ length (first6 t)=5%nat /\ sameB lo6 (front t) (reverse6 t)=true.
Proof.
  pose proof (use_each 15 _ partners t lo) as h.
  unfold check6 in h. rewrite !Bool.andb_true_iff,Z.leb_le,Nat.eqb_eq in h. tauto.
Qed.

Lemma exact5 s u z (len:length s=5%nat) :
  val (form s u) z=val (nth 0 s []) z + u*val (nth 1 s []) z + u^2*val (nth 2 s []) z+
    delta u * val (nth 3 s []) z + u^4*val (nth 4 s []) z.
Proof.
  destruct s as [|a [|b [|c [|d [|e [|f s]]]]]];cbn [length] in len;try discriminate.
  unfold form,blocks. cbn [nth skipn load].
  repeat first [rewrite ev_add|rewrite at_times|rewrite ev_nil]. ring.
Qed.

Lemma last t u z (lo:(t<15)%nat) : val (form (first6 t) u) z=final6 t u z.
Proof. exact (exact5 _ _ _ (proj1 (proj2 (parameters t lo)))). Qed.

Theorem pair6 t u e (lo:(t<15)%nat) (pos:0<=e)
    (input:val sextic (Z.of_nat t+15*u)=45*2^e) :
    pair lo6 (form (first6 t) u) (form (other6 t) u) (term6 t+4*e).
Proof.
  destruct (parameters t lo) as [p [_ table]].
  apply (install lo6 _ _ (term6 t+4*e) (9*45^4) room ltac:(lia) ltac:(lia)). intro z.
  pose proof (certificate _ _ _ room table u z) as eq.
  unfold front,reverse6 in eq.
  rewrite !eval_scale,eval_product,!eval_clear,eval_plain,ev_pow,eval_subst in eq.
  assert (linear:val (lin6 t) u=Z.of_nat t+15*u).
  { unfold lin6;rewrite ev_cons,ev_const;ring. }
  change (mon lo6) with sextic in eq. change (Z.of_nat 4) with 4 in eq.
  rewrite linear,input in eq.
  replace (9*45^4*(val (form (first6 t) u) z*val (form (other6 t) u) z))
    with (45^4*(3*val (form (first6 t) u) z*(3*val (form (other6 t) u) z))) by ring.
  replace (9*45^4*2^(term6 t+4*e)) with (9*2^term6 t*(45*2^e)^4).
  - exact eq.
  - replace (4*e) with (e*4) by ring. rewrite Z.pow_add_r,Z.pow_mul_r by lia. ring.
Qed.

Definition terms t u j := if Nat.eqb j 8 then form (first6 t) u else nth j fixed6 [].

Theorem group t u e (lo:(t<15)%nat) (pos:0<=e)
    (input:val sextic (Z.of_nat t+15*u)=45*2^e) : family lo6 9 (terms t u).
Proof.
  intros j h. unfold terms. destruct (Nat.eqb_spec j 8).
  - exists (form (other6 t) u),(term6 t+4*e). now apply pair6.
  - exact (binary_test _ _ _ _ (use_each 8 _ bases j ltac:(lia))).
Qed.

Lemma at_terms t u z j (lo:(t<15)%nat) :
    columns (terms t u) z j=column6 t u z j.
Proof. unfold columns,terms,column6. destruct (Nat.eqb j 8);[now apply last|reflexivity]. Qed.

Theorem excludes (many:collision lo6 9) n (power:highPower sextic 45 n 76) : False.
Proof.
  pose proof (unique6 _ (AtLimits.depth _ _ _ _ power ltac:(lia))) as one.
  destruct power as [e [le eq]].
  destruct (chosen n 15 ltac:(lia)) as [lo [h _]]. change (choose n 15<15)%nat in lo.
  assert (form:val sextic (Z.of_nat (choose n 15)+15*(n/15))=45*2^e) by (now rewrite <-h).
  destruct (many _ (group _ _ e lo ltac:(lia) form)) as [x [y [a [b [ne all]]]]].
  apply ne. apply one;[assumption|assumption|]. intros t z pos root.
  apply (read_word _ _ _ _ _ _ a b all z root).
  intros i m. rewrite at_terms by exact lo. apply identity.
Qed.

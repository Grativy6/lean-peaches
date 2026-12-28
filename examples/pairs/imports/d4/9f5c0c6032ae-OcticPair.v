(* Octic. The common factor 315 is cleared separately in each direction. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
Require Import LiftBits WordRows LocalSamples LiftRoots Denominators IntegerForms Canonical53
  Partners ClearFactors Generators53 Decode53 LocalExclusion AtLimits OcticData.
Import ListNotations.
Open Scope Z_scope.

Definition right_at n g :=
   forall z,rel (val octic z) (315*val g z) (last8 (a n) (choose n 5) (choose n 7) (n-z) z).

Theorem special n e (pos:0<=e) (h:val octic n=315*2^e) :
   exists g,binary lo8 g /\ right_at n g.
Proof.
  destruct (entries n e h) as [[pa [ea [xa ya]]] [[pb [eb [xb yb]]] [pc [ec [xc yc]]]]].
  destruct (ClearFactors.combine _ _ _ _ _ xa xb xc) as [g original].
  destruct (ClearFactors.combine _ _ _ _ _ ya yb yc) as [v reverse0].
  exists g. split.
  - exists v,(e+D (a n)+D (b n)+D (c n)).
    apply (install lo8 _ _ (e+D (a n)+D (b n)+D (c n)) (315*315) big ltac:(lia) ltac:(lia)).
    intro z. specialize (original z). specialize (reverse0 z). rewrite eval_linear in original.
    replace (315*315*(val g z*val v z)) with (315*val g z*(315*val v z)) by ring.
    eapply step_rel;[exact (product _ _ _ _ _ original reverse0)|].
    replace ((n-z)*val (part8 (a n)) z*val (part8 (b n)) z*val (part8 (c n)) z*
              (val (fall octic n) z*val (V (a n)) z*val (V (b n)) z*val (V (c n)) z))
      with ((n-z)*val (fall octic n) z*(val (part8 (a n)) z*val (V (a n)) z)*
           (val (part8 (b n)) z*val (V (b n)) z)*(val (part8 (c n)) z*val (V (c n)) z)) by ring.
    replace (315*315*2^(e+D (a n)+D (b n)+D (c n)))
       with (val octic n*(9*2^D (a n))*(5*2^D (b n))*(7*2^D (c n)))
       by (rewrite h,!Z.pow_add_r by lia;ring).
    apply product;[|apply ec]. apply product;[|apply eb]. apply product;[apply exact_div|apply ea].
  - intro z. specialize (original z). rewrite eval_linear in original. exact original.
Qed.

Definition terms g j := if Nat.ltb j 11 then value8 j else g.
Theorem all g (p:binary lo8 g) : family lo8 12 (terms g).
Proof.
  intros j _;unfold terms. destruct (Nat.ltb_spec j 11) as [h|no];[|assumption].
  exact (binary_test _ _ _ _ (use_each _ _ fixed_rows j h)).
Qed.

Lemma at_divisor n g (right:right_at n g) t z d (pt:0<=t) (root:(2^t|val octic z))
    (obs:same t (315*d) (n-z)) :
    agree_at (2^t) 12 (column8 (a n) (choose n 5) (choose n 7) d z) (columns (terms g) z).
Proof.
  intros j _;unfold column8,columns,terms. destruct (Nat.ltb j 11);[apply identity|].
  apply (MoveSamples.odd_scale t 315 _ _ pt eq_refl). apply rev.
  eapply (step_rel _ _ (last8 (a n) (choose n 5) (choose n 7) (n-z) z)).
  - unfold rel. eapply Z.divide_trans;[exact root|exact (right z)].
  - unfold last8. rewrite !Z.mul_assoc.
    apply product;[|apply identity]. apply product;[|apply identity].
    apply product;[apply rev;exact obs|apply identity].
Qed.

Theorem excludes (many:collision lo8 12) n (power:highPower octic 315 n 108) : False.
Proof.
  pose proof (unique8 _ (AtLimits.depth _ _ _ _ power ltac:(lia))) as one.
  destruct power as [e [le eq]].
  destruct (special n e ltac:(lia) eq) as [g [p right]].
  destruct (many _ (all _ p)) as [x [y [px [py [ne sum]]]]].
  apply ne. apply one;[assumption|assumption|]. intros t z d u h near.
  exact (read_word _ _ _ _ _ _ px py sum z h _ (at_divisor n g right t z d u h near)).
Qed.

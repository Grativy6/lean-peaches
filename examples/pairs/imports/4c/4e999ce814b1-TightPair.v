(* Local inputs supplied by the binary-root model in Lean.
   This chapter checks the arithmetic for every count function
   obeying those inputs. It does not construct the root space. *)
From Stdlib Require Import Arith PeanoNat Lia.

Definition depth g := (g+3)*(g+4)/2+(g+3).
Definition fits m e g := 2<=g /\ depth g < m /\ 6*g < m /\
                         e+3*g<=m /\ 2*(m+e)<2^g.
Definition reading := nat -> nat -> nat -> nat -> nat -> nat -> nat -> Prop.
Definition safety := nat -> nat -> nat -> Prop.

Definition local_inputs (count:nat -> nat) :=
  exists (see:reading) (safe:safety),
  (forall b m g t R H J, b<=1 -> 2<=g -> depth g < m ->
    b < 2^m -> 2^m*t+b < 2^R -> H+R <= J+1 -> J < 2^(g+1) ->
    2*(H+R)<=2^(g+1) -> count (2^m*t+b) <> 2^m*t+b ->
    exists a, see b m R J H a t) /\
  (forall b m g t R H J a, b<=1 -> b<=J -> J+1<2^g ->
    b+2*g<3*g -> 3*g<=m -> m<=H -> R+3*g<=2*m ->
    see b m R J H a t -> safe a J (3*g)) /\
  (forall b m g t R H J a, b<=1 -> b<=J -> J+1<2^g ->
    6*g<m -> m<=H -> R<=H -> H+R<=J+1 ->
    safe a J (3*g) -> see b m R J H a t -> False).

Definition twin k := forall count, local_inputs count ->
                      count k = k /\ count (k+1) = k+1.

Lemma positive e : 0<2^e.
Proof. pose proof (Nat.pow_nonzero 2 e ltac:(lia)). lia. Qed.

Theorem interior m e g t (plan:fits m e g) (ht:t<2^e) : twin (2^m*t).
Proof.
  destruct plan as [large [depth_ok [low [width size]]]].
  intros count [see [safe [arrive [erase impossible]]]].
  set (R := m+e).
  set (J := 2*R-1).
  assert (tail:R+R <= J+1) by (unfold J; lia).
  assert (short:J+1 < 2^g) by (unfold J,R; lia).
  assert (at_base:1<2^m) by (apply Nat.pow_gt_1; lia).
  assert (one:forall b, b<=1 -> count (2^m*t+b)=2^m*t+b).
  { intros b hb. destruct (Nat.eq_dec (count (2^m*t+b)) (2^m*t+b)) as [eq|ne]; [exact eq|].
    assert (top:2^m*t+b<2^R).
    { unfold R. rewrite Nat.pow_add_r.
      pose proof (Nat.mul_le_mono_l (t+1) (2^e) (2^m) ltac:(lia)) as up.
      rewrite Nat.mul_add_distr_l, Nat.mul_1_r in up. lia. }
    assert (big:2^(g+1)=2^g*2) by (rewrite Nat.pow_add_r; reflexivity).
    destruct (arrive b m g t R R J hb large depth_ok ltac:(lia) top tail
      ltac:(lia) ltac:(lia) ne) as [a read].
    pose proof (erase b m g t R R J a hb ltac:(lia) short
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) read) as clean.
    exact (False_rect _ (impossible b m g t R R J a hb ltac:(lia) short low
        ltac:(lia) ltac:(lia) tail clean read)). }
  split; [specialize (one 0 ltac:(lia)); rewrite Nat.add_0_r in one; exact one|apply one;lia].
Qed.

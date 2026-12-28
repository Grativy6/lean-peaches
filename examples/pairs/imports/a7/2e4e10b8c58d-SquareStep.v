(* A coefficient form of the product rule. The formal square root
   of 1-c t^2 obeys an especially simple two-step recursion. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import SeriesHead CenteredPairs.
Open Scope Z_scope.

Definition euler (x:seq) (n:nat) := Z.of_nat n*x n.
Lemma product_rule f g i : euler (mul f g) i = mul (euler f) g i + mul f (euler g) i.
Proof.
  revert f. induction i;intro f.
  - rewrite !zero;unfold euler. change (Z.of_nat O) with 0. ring.
  - rewrite !succ.
    assert (H:mul (tl (euler f)) g i = mul (euler (tl f)) g i + mul (tl f) g i).
    { rewrite <-additive. apply head_eq;[|easy].
      intros j _. unfold tl,euler,plus. rewrite Nat2Z.inj_succ. ring. }
    rewrite H. specialize (IHi (tl f)). unfold euler at 1 in IHi.
    unfold euler at 1. rewrite succ,Nat2Z.inj_succ.
    replace (euler f O) with 0 by (unfold euler;easy).
    replace (euler g (S i)) with (Z.succ (Z.of_nat i)*g (S i))
      by (unfold euler;now rewrite Nat2Z.inj_succ).
    nia.
Qed.

Lemma lag f g i : mul (behind f) g i=behind (mul f g) i.
Proof.
  destruct i as [|[|i]].
  - rewrite zero. change (0*g O=0). ring.
  - rewrite succ,zero. change (0*g (S O)+0*g O=0). ring.
  - rewrite !succ. change (0*g (S (S i)) + (0*g (S i)+mul f g i)=mul f g i). ring.
Qed.
Definition op c b p := plus (mul (block c) (euler p)) (scale b (behind p)).
Lemma square_op c f n : op c (2*c) (sq f) n=2*mul (op c c f) f n.
Proof.
  assert (E:mul (block c) (euler (sq f)) n=
            2*mul (block c) (mul (euler f) f) n).
  { rewrite comm,(comm (block c)),<-scaled. apply head_eq;[|easy].
    intros i I. unfold sq,scale. rewrite product_rule,(comm f (euler f)). ring. }
  unfold op. rewrite additive,scaled,lag,assoc.
  unfold plus,scale at 1. rewrite E. unfold sq;ring.
Qed.

Definition still c b p m := forall i,(i<=m)%nat -> op c b p i=0.
Definition recurs (m:nat) c (f:seq) :=
  ((1<=m)%nat -> f 1%nat=0) /\
  forall i,(S (S i)<=m)%nat -> Z.of_nat (S (S i))*f (S (S i))=c*(Z.of_nat i-1)*f i.

Lemma op_one c b p : op c b p 1%nat=p 1%nat.
Proof.
  unfold op,plus,scale. rewrite block_mul.
  unfold behind,euler. change (Z.of_nat 1) with 1. ring.
Qed.
Lemma op_two c b p n : op c b p (S (S n)) =
  Z.of_nat (S (S n))*p (S (S n))-(c*Z.of_nat n-b)*p n.
Proof.
  unfold op,plus,scale. rewrite block_mul. cbn [behind]. unfold euler;ring.
Qed.

Lemma half c p m : still c c p m <-> recurs m c p.
Proof.
  split.
  - intro H. split.
    + intro E. rewrite <-(op_one c c). apply H;easy.
    + intros i E. specialize (H _ E). rewrite op_two in H;nia.
  - intros [D H] [|[|i]] E.
    + unfold op,plus,scale. rewrite block_mul. cbn [behind].
      unfold euler. change (Z.of_nat 0) with 0. ring.
    + rewrite op_one. now apply D.
    + rewrite op_two,H by easy. ring.
Qed.
Lemma full c p m s : p O=s ->
    (still c (2*c) p m <-> forall i,(i<=m)%nat -> p i=s*block c i).
Proof.
  intro A. split.
  - intros H i. induction i using lt_wf_ind. intro I.
    specialize (H _ I). destruct i as [|[|i]].
    + rewrite A. cbn [block]. ring.
    + rewrite op_one in H. rewrite H. cbn [block];ring.
    + rewrite op_two,(H0 i ltac:(lia) ltac:(lia)) in H.
      destruct i as [|[|[|i]]];cbn [block] in H |- *;
       rewrite ?Nat2Z.inj_succ in H; change (Z.of_nat 0) with 0 in *;nia.
  - intros E [|[|i]] J.
    + unfold op,plus,scale. rewrite block_mul. cbn [behind]. unfold euler.
      change (Z.of_nat 0) with 0. ring.
    + rewrite op_one,E by lia;cbn [block];ring.
    + rewrite op_two,!E by lia. destruct i as [|[|[|i]]];cbn [block];
        rewrite ?Nat2Z.inj_succ;change (Z.of_nat 0) with 0;ring.
Qed.

Lemma vanishes f g m : g O<>0 -> ((forall i,(i<=m)%nat -> mul f g i=0) <->
   (forall i,(i<=m)%nat -> f i=0)).
Proof.
  intro G. assert (T:forall i,mul (fun _=>0) g i=0).
  { induction i;[rewrite zero;ring|]. rewrite succ. unfold tl. rewrite IHi;ring. }
  split.
  - intro H. apply (cancel f (fun _=>0) g m G). intros i J;now rewrite T,H.
  - intros H i J. rewrite <-(T i). apply head_eq;[intros;apply H;lia|easy].
Qed.
Theorem equation c f m s : s<>0 -> f O=s ->
   (model (block c) m s f <-> recurs m c f).
Proof.
  intros N A. unfold model. rewrite <- (full c (sq f) m (s*s) ltac:(unfold sq;rewrite zero,A;easy)).
  rewrite <-half. unfold still. set (h:=op c c f).
  rewrite <-(vanishes h f m ltac:(congruence)). unfold h.
  split.
  - intros [_ H] i I. specialize (H _ I). rewrite square_op in H;lia.
  - intro H. split;[easy|]. intros i I. rewrite square_op,H by easy;ring.
Qed.

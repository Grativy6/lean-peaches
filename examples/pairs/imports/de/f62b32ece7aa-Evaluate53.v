(* A reduced integer product has the same value at any of the chosen
   complex points as the unreduced product. *)
From Stdlib Require Import Reals Psatz List Arith ZArith.
Require Import Denominators IntegerForms Canonical53 ComplexPairs.
Import ListNotations.
Open Scope R_scope.

Lemma nil_zero a : add a (real 0)=a.
Proof. destruct a. unfold add,real;cbn [fst snd];f_equal;ring. Qed.
Lemma zero_nil a : add (real 0) a=a.
Proof. destruct a. unfold add,real;cbn [fst snd];f_equal;ring. Qed.
Lemma zero_mul a : mul (real 0) a=real 0.
Proof. unfold mul,real;cbn [fst snd];f_equal;ring. Qed.
Lemma mul_zero a : mul a (real 0)=real 0.
Proof. unfold mul,real;cbn [fst snd];f_equal;ring. Qed.

Lemma at_const c z : value [c] z=ofZ c.
Proof. rewrite at_cons,at_nil,mul_zero,nil_zero. reflexivity. Qed.
Lemma sum_at p q z : value (IntegerForms.add p q) z = add (value p z) (value q z).
Proof.
  revert q. induction p as [|a p ih];intros [|b q];cbn [IntegerForms.add];
    try (rewrite at_nil,zero_nil;reflexivity);try (rewrite at_nil,nil_zero;reflexivity).
  rewrite !at_cons,ih. unfold add,mul,ofZ,real;cbn [fst snd]. rewrite plus_IZR. f_equal;ring.
Qed.
Lemma scale_at c p z : value (times c p) z=mul (ofZ c) (value p z).
Proof.
  induction p as [|a p ih];[rewrite at_nil;apply eq_sym,mul_zero|].
  change (value ((c*a)%Z::times c p) z = mul (ofZ c) (value (a::p) z)).
  rewrite !at_cons,ih. unfold add,mul,ofZ,real;cbn [fst snd];rewrite mult_IZR;f_equal;ring.
Qed.
Lemma mul_at p q z : value (mulp p q) z=mul (value p z) (value q z).
Proof.
  induction p as [|a p ih];[rewrite at_nil;apply eq_sym,zero_mul|].
  cbn [mulp]. rewrite sum_at,scale_at,!at_cons,ih.
  unfold add,mul,ofZ,real;cbn [fst snd];f_equal;ring.
Qed.
Lemma pack p z : value (p++[0%Z]) z=value p z.
Proof.
  induction p as [|a p ih].
  - change (value [0%Z] z=value [] z). rewrite at_const;reflexivity.
  - cbn [List.app]. now rewrite !at_cons,ih.
Qed.
Lemma zero_at f z : value (zero f) z=real 0.
Proof.
  unfold zero. induction (length f);[reflexivity|]. cbn [repeat]. rewrite at_cons,IHn,mul_zero,nil_zero.
  reflexivity.
Qed.

Lemma at_root f z (nonempty:(0<length f)%nat) (root:value (mon f) z=real 0) p :
    value (red f p) z=value p z.
Proof.
  induction p as [|a p ih];[apply zero_at|].
  change (value (step f a (red f p)) z=value (a::p) z).
  rewrite <-pack,flatten by (auto using length_red).
  rewrite sum_at,scale_at,root,mul_zero,nil_zero,!at_cons,ih;reflexivity.
Qed.

Theorem view f z (nonempty:(0<length f)%nat) (root:value (mon f) z=real 0) p q d
    (joined:pair f p q d) :
    size (value p z)*size (value q z)=(IZR (2^d))^2.
Proof.
  pose proof (f_equal (fun y=>value y z) (proj2 joined)) as h. cbv beta in h.
  rewrite !(at_root _ _ nonempty root),mul_at,at_const in h.
  rewrite <-prod_size,h. apply real_size.
Qed.

Lemma live f z (nonempty:(0<length f)%nat) (root:value (mon f) z=real 0) p q d
    (joined:pair f p q d) : 0<size (value p z).
Proof.
  pose proof (view _ _ nonempty root _ _ _ joined) as h.
  assert (positive:0<IZR (2^d)).
  { change (IZR 0 < IZR (2^d)). apply IZR_lt. apply Z.pow_pos_nonneg;[lia|apply joined]. }
  pose proof (pos_size (value p z)).
  pose proof (pos_size (value q z)). nra.
Qed.

Lemma power_at p z n : size (value (powp p n) z)=size (value p z)^n.
Proof.
  induction n as [|n ih];cbn [powp].
  - rewrite at_const. unfold ofZ. rewrite real_size;cbn;ring.
  - rewrite mul_at,prod_size,ih;reflexivity.
Qed.

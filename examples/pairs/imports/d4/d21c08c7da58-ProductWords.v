(* Products and bounded partner prices, constructed with no choice of an
   infinite sequence of witnesses. Large exponents need not be evaluated. *)
From Stdlib Require Import List Arith ZArith Lia.
Require Import LiftBits WordRows LocalSamples Denominators IntegerForms Canonical53 Partners.
Import ListNotations.
Open Scope Z_scope.

Fixpoint input (p:nat->pol) (n:nat) (x:vec) :=
  match n with
  | O=>[1]
  | S k=>mulp (input p k x) (powp (p k) (Z.to_nat (x k)))
  end.

Definition fits n (m:nat) (x:vec) :=
    forall i,(i<n)%nat -> 0<=x i<Z.of_nat m.
Lemma legal n m x (h:fits n m x) : valid n x.
Proof. intros i b;apply (h _ b). Qed.
Lemma before n m x (h:fits (S n) m x) : fits n m x.
Proof. intros i b;apply h;lia. Qed.
Lemma input_at p n x (h:valid n x) z :
    val (input p n x) z=word n (columns p z) x.
Proof.
  unfold word,columns. induction n as [|n ih];cbn [input prod].
  - apply ev_const.
  - rewrite ev_mul,ev_pow,Z2Nat.id,ih;[reflexivity|intros i hi;apply h;lia|apply h;lia].
Qed.

Lemma unit_pair f (pos:(0<length f)%nat) : pair f [1] [1] 0.
Proof.
  apply (install f _ _ 0 1 pos ltac:(lia) ltac:(lia)). intro z.
  rewrite ev_const. apply identity.
Qed.
Lemma join f a b c d x y (pos:(0<length f)%nat) (s:pair f a b x) (t:pair f c d y) :
    pair f (mulp a c) (mulp b d) (x+y).
Proof.
  pose proof (proj1 s). pose proof (proj1 t).
  apply (install f _ _ (x+y) 1 pos ltac:(lia) ltac:(lia)). intro z.
  rewrite !ev_mul,!Z.mul_1_l,Z.pow_add_r by lia.
  replace (val a z*val c z*(val b z*val d z)) with
    (val a z*val b z*(val c z*val d z)) by ring.
  apply product;now apply pair_ok.
Qed.
Lemma raise_pair f a b x (pos:(0<length f)%nat) (h:pair f a b x) n :
    pair f (powp a n) (powp b n) (x*Z.of_nat n).
Proof.
  induction n as [|n ih].
  - change (Z.of_nat 0) with 0. rewrite Z.mul_0_r. now apply unit_pair.
  - rewrite Nat2Z.inj_succ.
    replace (x*Z.succ (Z.of_nat n)) with (x+x*Z.of_nat n) by ring.
    exact (join _ _ _ _ _ _ _ pos h ih).
Qed.

Theorem bounded f n p (pos:(0<length f)%nat) (all:family f n p) :
   exists c:nat,forall m x,fits n m x ->
    exists v d,pair f (input p n x) v d /\ d<=Z.of_nat (c*m).
Proof.
  induction n as [|n ih].
  - exists O. intros m x _. exists [1],0. split;[now apply unit_pair|lia].
  - destruct (all n ltac:(lia)) as [w [k kw]]. pose proof (proj1 kw) as nz.
    destruct (ih ltac:(intros j t;apply all;lia)) as [c prior].
    exists (c+Z.to_nat k)%nat. intros m x h.
    destruct (prior m x (before _ _ _ h)) as [v [d [th l]]].
    exists (mulp v (powp w (Z.to_nat (x n)))),(d+k*Z.of_nat (Z.to_nat (x n))).
    split;[exact (join _ _ _ _ _ _ _ pos th (raise_pair _ _ _ _ pos kw _))|].
    pose proof (h n ltac:(lia)). rewrite !Nat2Z.inj_mul,Nat2Z.inj_add,!Z2Nat.id in * by lia.
    nia.
Qed.

Lemma remove_partner f n p (pos:(0<length f)%nat) x y z (v:pol) d
    (a:valid n x) (b:valid n y) (anchor:pair f z v d)
    (eq:red f (mulp (input p n x) v)=red f (mulp (input p n y) v)) :
    same_word f n p x y.
Proof.
  assert (s:shadow f (input p n x) (input p n y)).
  { exists (2^d). split;[apply Z.pow_pos_nonneg;[lia|exact (proj1 anchor)]|].
    intro t. pose proof (from_reduction _ _ _ pos eq t) as u.
    rewrite !ev_mul in u. pose proof (pair_ok _ _ _ _ pos anchor t) as e.
    replace (2^d*(val (input p n x) t-val (input p n y) t)) with
     (val z t*(val (input p n x) t*val v t-val (input p n y) t*val v t)-
      (val z t*val v t-2^d)*(val (input p n x) t-val (input p n y) t)) by ring.
    apply Z.divide_sub_r;[apply Z.divide_mul_r,u|apply Z.divide_mul_l,e]. }
  intro t. rewrite <-(input_at p _ _ a),<-(input_at p _ _ b).
  exact (from_reduction _ _ _ pos (canonical _ _ _ pos s) t).
Qed.

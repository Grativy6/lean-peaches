(* A finite choice of binary representatives for each exponent box. *)
From Stdlib Require Import List Arith ZArith Lia.
Require Import LiftBits WordRows LocalSamples MoveSamples LiftRoots Denominators
  IntegerForms Canonical53 Partners SeedCheck.
Require SplitRows PolynomialRows.
Import ListNotations.
Open Scope Z_scope.

Definition points f k := forall h,0<=h -> exists z:vec,
  apart k z /\ forall i, (i<k)%nat -> (2^h | val (mon f) (z i)).

Lemma choices (P:nat->Z->Prop) k (h:forall i,(i<k)%nat -> exists x,P i x) :
    exists z:vec,forall i,(i<k)%nat -> P i (z i).
Proof.
  induction k as [|k ih].
  - exists (fun _=>0). intros;lia.
  - destruct (h k ltac:(lia)) as [u t].
    destruct (ih ltac:(intros i m;apply h;lia)) as [z eq].
    exists (fun i=>if Nat.eq_dec i k then u else z i). intros i m.
    destruct (Nat.eq_dec i k) as [->|ne];[assumption|apply eq;lia].
Qed.

Lemma lift_table f w d seeds k (ok:covers (mon f) w d seeds k=true) : points f k.
Proof.
  intros h pos.
  destruct (choices (fun i x=>same w x (point seeds i) /\ (2^h|val (mon f) x))
    k (fun i m=>lift _ _ _ _ (good_seed _ _ _ _ _ ok i m) h pos)) as [z pre].
  exists z. split;[|intros;apply pre;assumption].
  intros i j a b eq. apply (distinct _ _ _ _ _ ok _ _ a b).
  pose proof (proj1 (good_seed _ _ _ _ _ ok i a)).
  eapply chain;[apply rev;apply (lower 5 w);[lia|exact (proj1 (pre _ a))]|].
  eapply chain;[exact eq|apply (lower 5 w);[lia|exact (proj1 (pre _ b))]].
Qed.

Theorem four : points lo4 4.
Proof. exact (lift_table lo4 _ _ _ _ survey4). Qed.
Theorem six : points lo6 6.
Proof. exact (lift_table lo6 _ _ _ _ survey6). Qed.
Theorem eight : points lo8 8.
Proof. exact (lift_table lo8 _ _ _ _ survey8). Qed.

Definition depth := SplitRows.depth.
Lemma at_level f p v d h z (pos:(0<length f)%nat)
    (pv:pair f p v d) (hi:d<h) (sample:(2^h | val (mon f) z)) :
    val p z<>0 /\ Z.of_nat (depth (val p z))<=d /\ (2^d|val p z*val v z).
Proof.
  pose proof (proj1 pv) as pd. pose proof (pair_ok _ _ _ _ pos pv z) as eq.
  pose proof (Z.divide_trans _ _ _ sample eq) as large.
  pose proof (below (d+1) h _ ltac:(lia) large) as B.
  pose proof (below d h _ ltac:(lia) large) as A.
  assert (never:~(2^(d+1)|val p z)).
  { intro bad. assert (q:(2^(d+1)|2^d)).
    { replace (2^d) with (val p z*val v z-(val p z*val v z-2^d)) at 1 by ring.
      apply Z.divide_sub_r;[apply Z.divide_mul_l,bad|exact B]. }
    rewrite Z.pow_add_r in q by lia.
    pose proof (Z.pow_pos_nonneg 2 d ltac:(lia) pd).
    pose proof (Z.divide_pos_le _ _ H q). change (2^1) with 2 in H0;lia. }
  assert (cast:PolynomialRows.bits (Z.to_nat (d+1))=2^(d+1)).
  { unfold PolynomialRows.bits;now rewrite Z2Nat.id by lia. }
  destruct (SplitRows.far (Z.to_nat (d+1)) (val p z) ltac:(now rewrite cast)) as [nz e].
  split;[exact nz|]. split;[unfold depth;lia|].
  replace (val p z*val v z) with ((val p z*val v z-2^d)+2^d) by ring.
  apply Z.divide_add_r;[exact A|apply Z.divide_refl].
Qed.

Lemma move a b d v (pos:0<=d) (na:a<>0) (nb:b<>0)
    (le:(depth a<=depth b)%nat) (paid:(2^d|a*v)) : (2^d|b*v).
Proof.
  destruct (SplitRows.extract a na) as [u e].
  destruct (SplitRows.extract b nb) as [w l].
  pose proof (SplitRows.raise_bits _ _ le) as [k f].
  rewrite e in paid at 1. fold depth in paid.
  replace (PolynomialRows.bits (depth a)*(2*u+1)*v) with
    ((2*u+1)*(PolynomialRows.bits (depth a)*v)) in paid by ring.
  assert (m:(2^d|PolynomialRows.bits (depth a)*v)).
  { apply (strip _ (2*u+1) _ pos);[replace (2*u+1) with (1+u*2) by ring;rewrite Z.mod_add by lia;reflexivity|exact paid]. }
  rewrite l at 1. fold depth. rewrite f.
  replace (k*PolynomialRows.bits (depth a)*(2*w+1)*v)
     with (k*(2*w+1)*(PolynomialRows.bits (depth a)*v)) by ring.
  apply Z.divide_mul_r,m.
Qed.

Theorem coefficient_bound f (z:vec) h p v d q
    (pos:(0<length f)%nat) (sep:apart (length f) z)
    (root:forall i,(i<length f)%nat -> (2^h|val (mon f) (z i)))
    (pv:pair f p v d) (hi:d<h)
    (cheap:forall i,(i<length f)%nat -> (depth (val p (z i))<=depth (val q (z i)))%nat)
    (nz:forall i,(i<length f)%nat->val q (z i)<>0) :
   forall x,In x (red f (mulp q v)) -> (2^d|2^(4*Z.of_nat (length f))*x).
Proof.
  apply (denominators _ z _ _ (proj1 pv) sep);
    [rewrite length_red by exact pos;lia|].
  intros i m. destruct (at_level _ _ _ _ _ _ pos pv hi (root _ m)) as [a [_ b]].
  pose proof (move _ _ _ _ (proj1 pv) a (nz i m) (cheap _ m) b) as unit.
  pose proof (reduced f (mulp q v) (z i) pos) as r. rewrite ev_mul in r.
  pose proof (Z.divide_trans _ _ _ (root _ m) r) as e.
  replace (val (red f (mulp q v)) (z i)) with
      ((val (red f (mulp q v)) (z i)-val q (z i)*val v (z i))+val q (z i)*val v (z i)) by ring.
  apply Z.divide_add_r;[apply (below _ h);[pose proof (proj1 pv);lia|exact e]|exact unit].
Qed.

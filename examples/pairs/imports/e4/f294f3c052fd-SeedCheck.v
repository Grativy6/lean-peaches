From Stdlib Require Import Arith ZArith List Bool Lia.
Require Import LiftBits WordRows Reconstruction Readings53 Generators53 Decode53 LocalSamples MoveSamples LiftRoots.
Import ListNotations.
Open Scope Z_scope.

Definition covers f w t xs k :=
  (5<=?w) && (0<=?t) && (t<=?4) && (9<=?w+t) &&
  each k (fun i=>let z:=point xs i in
    (val f z mod 2^(w+t) =? 0) &&
    (existsb (fun v=>(v<=?t) && (slope f z z mod 2^(v+1) =? 2^v)) [0;1;2;3;4]) &&
    (each k (fun j=>Nat.eqb i j || negb (z mod 32 =? point xs j mod 32)))) &&
  each 512 (fun a=>negb (val f (Z.of_nat a) mod 512 =? 0) ||
    existsb (fun z=>Z.eqb (Z.of_nat a mod 32) (point xs z mod 32)) (seq O k)).

Lemma good_seed f w t xs k (ok:covers f w t xs k=true) i (hi:(i<k)%nat) :
    seed_ok f w t (point xs i).
Proof.
  unfold covers in ok. rewrite !Bool.andb_true_iff,!Z.leb_le in ok.
  destruct ok as [[[[[a b] c] _] rows] _].
  pose proof (use_each _ _ rows i hi) as h.
  rewrite !Bool.andb_true_iff,Z.eqb_eq,existsb_exists in h.
  destruct h as [[p [v [m r]]] _].
  rewrite Bool.andb_true_iff,Z.leb_le,Z.eqb_eq in r.
  unfold seed_ok;split;[lia|]. split;[lia|]. split.
  - apply Z.mod_divide;[pose proof (Z.pow_pos_nonneg 2 (w+t) ltac:(lia) ltac:(lia));lia|exact p].
  - exists v. cbn in m. split;[lia|tauto].
Qed.

Lemma distinct f w t xs k (ok:covers f w t xs k=true)
    i j (hi:(i<k)%nat) (hj:(j<k)%nat)
    (eq:same 5 (point xs i) (point xs j)) : i=j.
Proof.
  unfold covers in ok. rewrite !Bool.andb_true_iff in ok.
  destruct ok as [[_ rows] _]. pose proof (use_each _ _ rows i hi) as h.
  apply Bool.andb_true_iff in h. pose proof (use_each _ _ (proj2 h) j hj) as d.
  apply Bool.orb_true_iff in d. destruct d as [u|x];[now apply Nat.eqb_eq|].
  apply Bool.negb_true_iff,Z.eqb_neq in x.
  apply mod_iff in eq;[contradiction|lia].
Qed.

Theorem pick f w t xs k (ok:covers f w t xs k=true)
    n (hit:(2^(w+t)|val f n)) : exists i,(i<k)%nat /\ same w n (point xs i).
Proof.
  assert (depth:9<=w+t).
  { unfold covers in ok. rewrite !Bool.andb_true_iff,!Z.leb_le in ok. tauto. }
  pose proof (below 9 (w+t) _ ltac:(lia) hit) as p.
  set (a:=Z.to_nat (n mod 512)).
  assert (b:0<=n mod 512<512) by (apply Z.mod_pos_bound;lia).
  assert (m:(a<512)%nat) by (unfold a;lia).
  assert (close:same 9 (Z.of_nat a) n).
  { apply mod_iff;[lia|]. unfold a. rewrite Z2Nat.id by lia.
    change ((n mod 512) mod 512=n mod 512). apply Z.mod_mod;lia. }
  assert (pass:val f (Z.of_nat a) mod 512=0).
  { pose proof (val_copy _ f _ _ close) as h. apply mod_iff in h;[|lia].
    change (val f (Z.of_nat a) mod 512 = val f n mod 512) in h.
    rewrite h. apply Z.mod_divide;[lia|exact p]. }
  pose proof ok as ok0. unfold covers in ok0. apply Bool.andb_true_iff in ok0.
  pose proof (use_each _ _ (proj2 ok0) a m) as signal.
  cbv beta in signal. rewrite pass,Z.eqb_refl in signal. cbn [negb orb] in signal.
  apply existsb_exists in signal. destruct signal as [i [ii eq]].
  apply in_seq in ii. apply Z.eqb_eq in eq. assert (i0:(i<k)%nat) by lia.
  exists i. split;[exact i0|]. apply (deepen _ _ _ _ _ (good_seed _ _ _ _ _ ok _ i0));[|assumption].
  eapply chain;[apply rev;exact (lower 5 9 _ _ ltac:(lia) close)|].
  apply mod_iff;[lia|exact eq].
Qed.

Lemma survey4 : covers quartic 28 1 seed4 4=true.
Proof. vm_compute. reflexivity. Qed.
Lemma survey6 : covers sextic 72 4 seed6 6=true.
Proof. vm_compute. reflexivity. Qed.
Lemma survey8 : covers octic 104 4 seed8 8=true.
Proof. vm_compute. reflexivity. Qed.

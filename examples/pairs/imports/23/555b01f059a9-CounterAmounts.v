(* Add a nonnegative, nondecreasing integer-valued polynomial
   correction. It can stay hidden at every other supplied address. *)
From Stdlib Require Import Arith ZArith List Lia Sorting.Permutation.
Require Import PolynomialRows SplitRows MeterForm LastNode CellLaw DeepCells.
Import ListNotations.
Local Open Scope Z_scope.


Lemma roots_paid f xs w (ok:good f xs) (positive:forall i,In i xs -> 0<=i)
    (base:forall x,0<=x -> deep w (f x)) x (pos:0<=x) :
    deep w (product x xs).
Proof.
  destruct (find_cell xs x) as [[i [h v]]|off].
  - pose proof (footing _ _ _ w ok h (positive i h) base) as floor.
    destruct (pull _ _ h) as [ys p].
    rewrite (prod_turn x _ _ p).
    rewrite (perm_rad _ _ _ p) in v;rewrite (same_price _ _ _ p) in floor.
    unfold price in floor;rewrite charges,Nat.add_comm in floor.
    destruct (side _ _ _ (proj1 (change_order _ _ _ p ok)) v) as [ny c].
    destruct (prod_exact x ys ny) as [u eq].
    apply (falls _ _ _ floor). unfold deep;rewrite concat.
    cbn [product];rewrite eq,c. destruct v as [m e];exists (m*(2*u+1));rewrite e;ring.
  - pose proof (outside _ _ _ ok off) as reach.
    assert (limit:(w<=cost x xs)%nat).
    { destruct (le_lt_dec w (cost x xs));[assumption|exfalso].
      apply (odd _ _ reach);eapply falls;[|exact (base x pos)];lia. }
    assert (miss:~In x xs) by (intro e;exact (off _ e (here _ _))).
    destruct (prod_exact _ _ miss) as [u eq].
    apply (falls _ _ _ limit);rewrite eq;apply Z.divide_factor_l.
Qed.

Lemma integral f i xs w d (ok:good f (i::xs)) (positive:forall j,In j (i::xs) -> 0<=j)
    (base:forall x,0<=x -> deep w (f x)) (enough:(w<=d+cost i xs)%nat)
    (rad:radius i (i::xs)=S d) x (pos:0<=x) : deep w (bits d*product x xs).
Proof.
  destruct (Z.eq_dec ((x-i) mod bits (S d)) 0) as [hit|miss].
  - assert (on:near i x (radius i (i::xs))) by
      (rewrite rad;apply Z.mod_divide;[apply nonzero|assumption]).
    destruct (side _ _ _ (proj1 ok) on) as [fresh c].
    destruct (prod_exact _ _ fresh) as [v e]. rewrite c in e.
    apply (falls _ _ _ enough);apply add_scale;rewrite e;apply Z.divide_factor_l.
  - assert (away:~near i x (S d)) by (intro h;apply miss,Z.mod_divide;[apply nonzero|exact h]).
    destruct (far _ _ away) as [nz cap].
    destruct (extract _ nz) as [v e].
    pose proof (roots_paid _ _ _ ok positive base x pos) as all.
    cbn [product] in all;rewrite e in all.
    apply (discard _ v). destruct all as [t z].
    destruct (raise_bits (depth (x-i)) d ltac:(lia)) as [u rem].
    exists (u*t);rewrite rem,<- (Z.mul_assoc u t (bits w));rewrite <-z;ring.
Qed.

Definition delta xs A d w x := bits d * product (x+A) xs / bits w.
Lemma exact_delta xs A d w x (safe:deep w (bits d * product (x+A) xs)) :
    bits w * delta xs A d w x = bits d * product (x+A) xs.
Proof.
  unfold delta;symmetry;apply Z.div_exact;[apply nonzero|].
  apply Z.mod_divide;[apply nonzero|exact safe].
Qed.

Lemma prod_nonneg xs A x y (cover:forall i,In i xs -> i<=A)
   (lo:0<=x) (le:x<=y) :
   0<=product (x+A) xs<=product (y+A) xs.
Proof.
  induction xs as [|i xs ih];[cbn [product];lia|].
  specialize (ih (fun j h=>cover j (or_intror h))).
  specialize (cover i (or_introl eq_refl));cbn [product];nia.
Qed.
Lemma upward xs A d w x y (cover:forall i,In i xs -> i<=A)
   (lo:0<=x) (le:x<=y) : 0<=delta xs A d w x<=delta xs A d w y.
Proof.
  pose proof (prod_nonneg _ _ _ _ cover lo le).
  pose proof (positive d);pose proof (positive w).
  unfold delta;split;[apply Z.div_pos|apply Z.div_le_mono];nia.
Qed.

Lemma agree_form d a f g (e:forall x,f x=g x) (h:form d a f) : form d a g.
Proof.
  destruct d.
  - intro x;rewrite <-e;apply h.
  - intro t;destruct (h t) as [u [p eq]]. exists u;split;[exact p|intro x;rewrite <-!e;auto].
Qed.
Lemma prod_translate xs A : form (length xs) 1 (fun x=>product (x+A) xs).
Proof.
  induction xs as [|i xs ih];[easy|].
  eapply agree_form;[|exact (times _ _ _ (i-A) ih)].
  intro x;cbn [product];ring.
Qed.

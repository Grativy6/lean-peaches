(* At each of the 44 cells only three finite projections are needed. *)
From Stdlib Require Import Arith List Lia ZArith.
Require Import FineCells AllLifts Table46 Fork46.
Require RowScale ShortPrice CountGate.
Open Scope nat_scope.

Definition top := 46*369+8.
Definition strict_miss x :=
  x<=46 \/ x=93 \/ exists p,2^p<RowScale.ways x 46<2^(p+1).
Definition checked_at z w := strict_miss (z mod 2^w).
Definition prefix r v z :=
  z<2^top /\ z mod 2^13=r /\ Nat.divide (2^(v+(top-13))) (RowScale.ways z 46) /\
  checked_at z 16 /\ checked_at z 377 /\ checked_at z top.
Definition sheet := forall r v, cell r v -> exists z,prefix r v z.

Lemma low_order k x d (h:RowScale.hit x k) (le:d<=2*k) :
    Nat.divide (2^d) (RowScale.ways x k).
Proof.
  destruct (proj2 (ShortPrice.half_count x k h)) as [m e].
  exists (m*2^(2*k-d)). unfold OddArithmetic.power in e.
  rewrite e,<-Nat.mul_assoc,<-Nat.pow_add_r. f_equal. f_equal. lia.
Qed.

Lemma size x b (p:RowScale.hit x 46) (l:7<=Nat.log2 x)
   (bound:b<=46*(Nat.log2 x-7)) : Nat.divide (2^b) (RowScale.ways x 46).
Proof.
  destruct p as [px [d eq]]. change (RowScale.ways x 46=2^d) in eq.
  pose proof (CountGate.has_size 6 46 x d eq ltac:(cbn;lia) ltac:(lia) ltac:(lia)) as a.
  rewrite eq. apply (weaker _ d);[lia|apply Nat.divide_refl].
Qed.

Lemma impossible x (p:RowScale.hit x 46) (bad:strict_miss x) : x=93.
Proof.
  destruct p as [l [d q]]. destruct bad as [a|[a|[b [h k]]]];try lia.
  change (RowScale.ways x 46=2^d) in q.
  rewrite q in h,k. apply Nat.pow_lt_mono_r_iff in h,k;lia.
Qed.

Lemma use_word r v z x w (c:cell r v) (data:prefix r v z)
    (atx:x mod 2^13=r) (p:RowScale.hit x 46)
    (lo:13<=w) (hi:w<=top) (len:Nat.log2 x<w)
    (d:Nat.divide (2^(w+3)) (RowScale.ways x 46)) (check:checked_at z w) : x=93.
Proof.
  destruct data as [_ [a [deep _]]].
  pose proof (proj1 (proj2 (FineCells.unpack _ _ c))) as cap.
  pose proof (proj1 (translated _ _ c _ _ atx a (w-13))) as same.
  assert (cut:x mod 2^(13+(w-13))=z mod 2^(13+(w-13))).
  { apply same. transitivity 0.
    - apply divisible. apply (weaker _ (w+3));[lia|exact d].
    - symmetry. apply divisible. apply (weaker _ (v+(top-13)));[lia|exact deep]. }
  replace (13+(w-13)) with w in cut by lia.
  pose proof (proj1 p) as live.
  rewrite (Nat.mod_small x) in cut by (apply (proj2 (Nat.log2_lt_pow2 x w ltac:(lia)));exact len).
  unfold checked_at in check. rewrite <-cut in check. exact (impossible x p check).
Qed.

Definition route a b :=
  13<=a /\ a+3<=92 /\ a<b /\ b+3<=46*(a-7) /\ b<top /\ top+3<=46*(b-7).

Theorem short : route 16 377.
Proof. unfold route,top;lia. Qed.
Theorem least a b (h:route a b) : 16<=a /\ 377<=b.
Proof. unfold route,top in h;lia. Qed.
Theorem two a : a+3<=92 -> 46*(a-7)<top+3.
Proof. unfold top;lia. Qed.

Theorem earlier (input:sheet) x (hit:RowScale.hit x 46)
  (young:Nat.log2 x<top) : x=93.
Proof.
  destruct (deep_cell x (low_order 46 x 16 hit ltac:(lia))) as [v c].
  destruct (input _ _ c) as [z data].
  pose proof (fun w => use_word _ _ _ _ w c data eq_refl hit) as H.
  destruct data as [_ [_ [_ [u [w f]]]]].
  pose proof short as [p [q [r [s [t m]]]]].
  destruct (lt_dec (Nat.log2 x) 16) as [i|i].
  - apply H with (w:=16);try assumption;try lia.
    exact (low_order _ _ _ hit q).
  - destruct (lt_dec (Nat.log2 x) 377) as [j|j].
    + apply H with (w:=377);try assumption;try lia. apply size;[exact hit|lia|lia].
    + apply H with (w:=top);try assumption;try lia. apply size;[exact hit|lia|lia].
Qed.

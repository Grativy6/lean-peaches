(* The first qualifying row may be a false alarm. Such a landing
   consumes at least two more bits than its starting row. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import PublicCounter BinaryRows.
Require RowScale SevenLamps ShortPrice OddArithmetic OddStop.

Definition hit k n := SevenLamps.widthCost n k.
Definition found k u z := exists n,u<=n<=z /\ hit k n.
Definition budget k u z := (size z k-size u k)/2+1.
Definition first_hit k u z := u<=z /\ hit k z /\ forall n,u<=n -> hit k n -> z<=n.
Definition covers k u t z := walk k u t=z /\ forall i,i<t -> walk k u i<>z.

Lemma paid k n : hit k n <-> k<n /\ exists b,count n k=pow b.
Proof. exact (SevenLamps.power_law n k). Qed.
Lemma fits k u b : count u k<=pow b <-> size u k<=b.
Proof. exact (Nat.log2_up_le_pow2 _ _ (positive_count u k)). Qed.
Lemma room k u : count u k<=pow (size u k).
Proof. apply fits. lia. Qed.
Lemma inside k u v (L:u<=v) : size u k<=size v k.
Proof. apply Nat.log2_up_le_mono. exact (ShortPrice.grows _ _ k L). Qed.
Lemma bounds k u (P:0<k) : u<=jump k u.
Proof. exact (proj1 (proj1 (jump_spec k u P))). Qed.
Lemma entry k u (P:0<k) : needed k u (jump k u).
Proof. exact (proj1 (proj2 (jump_spec k u P))). Qed.
Lemma least k u v (P:0<k) (L:u<=v) (D:needed k u v) : jump k u<=v.
Proof. exact (proj2 (proj2 (jump_spec k u P)) _ L D). Qed.
Lemma no_skip k u v (P:0<k) (L:u<=v) (H:hit k v) : jump k u<=v.
Proof.
  apply paid in H as [_ [b H]]. apply least;try assumption.
  unfold needed; rewrite H. apply OddArithmetic.big_dvd. apply fits.
  rewrite <- H. exact (ShortPrice.grows _ _ k L).
Qed.
Lemma fixed k u (P:0<k) (L:k<u) : jump k u=u <-> hit k u.
Proof.
  split.
  - intro E. pose proof (entry _ u P) as D. rewrite E in D.
    apply paid. split;[exact L|]. exists (size u k). apply Nat.le_antisymm;[apply room|].
    exact (Nat.divide_pos_le _ _ (positive_count u k) D).
  - intro H. apply Nat.le_antisymm;[exact (no_skip k u u P (Nat.le_refl _) H)|now apply bounds].
Qed.

Theorem monotone k u v (P:0<k) (L:u<=v) : jump k u<=jump k v.
Proof.
  apply least;[exact P|pose proof (bounds _ v P);lia|]. unfold needed.
  apply Nat.divide_trans with (pow (size v k)).
  - apply OddArithmetic.big_dvd,inside,L.
  - exact (entry k v P).
Qed.
Theorem same k u v (P:0<k) (L:u<=v) :
  jump k v=jump k u <-> v<=jump k u /\ needed k v (jump k u).
Proof.
  split.
  - intros <-. exact (conj (bounds k v P) (entry k v P)).
  - intros [A D]. apply Nat.le_antisymm;[exact (least _ _ _ P A D)|now apply monotone].
Qed.

Lemma grows k u t (P:0<k) : u<=walk k u t.
Proof.
  induction t;[apply Nat.le_refl|]. cbn [walk]. eapply Nat.le_trans;[exact IHt|now apply bounds].
Qed.
Lemma walk_mono k u v t (P:0<k) (L:u<=v) : walk k u t<=walk k v t.
Proof. induction t;[exact L|cbn [walk];now apply monotone]. Qed.
Lemma from_second k u t : walk k (jump k u) t=walk k u (S t).
Proof. induction t;[reflexivity|cbn [walk];now rewrite IHt]. Qed.
Theorem between k u v t (P:0<k) (L:u<=v<=jump k u) :
  walk k u t<=walk k v t<=walk k u (S t).
Proof. rewrite <-from_second. split;apply walk_mono;lia. Qed.
Lemma before_hit k u n t (P:0<k) (L:u<=n) (H:hit k n) : walk k u t<=n.
Proof. induction t;[exact L|cbn [walk];now apply no_skip]. Qed.
Lemma past k u j t (P:0<k) (I:j<=t) : walk k u j<=walk k u t.
Proof.
  induction I;[lia|]. cbn [walk]. eapply Nat.le_trans;[exact IHI|now apply bounds].
Qed.
Theorem arrival k u v n t r (P:0<k) (L:u<=v<=jump k u)
  (T:covers k u t n) (R:covers k v r n) : r<=t<=S r.
Proof.
  destruct T as [T A],R as [R B]. pose proof (between _ _ _ t P L) as G.
  pose proof (between _ _ _ r P L) as J. split.
  - destruct (le_dec r t);[assumption|]. specialize (B t ltac:(lia)).
    pose proof (past _ v t r P ltac:(lia));lia.
  - destruct (le_dec t (S r));[assumption|]. specialize (A (S r) ltac:(lia)).
    pose proof (past _ u (S r) t P ltac:(lia));lia.
Qed.

Lemma advance k u t (P:0<k) (L:k<u) :
  hit k (walk k u t) \/ u+t<=walk k u t.
Proof.
  induction t as [|t I];[right;cbn;lia|].
  pose proof (grows _ u t P).
  pose proof (fixed k (walk k u t) P ltac:(lia)) as F.
  pose proof (bounds _ (walk k u t) P). cbn [walk].
  destruct (Nat.eq_dec (jump k (walk k u t)) (walk k u t)) as [E|E].
  - rewrite E;left;now apply F.
  - destruct I as [Q|Q];[apply F in Q;contradiction|right;lia].
Qed.

Lemma cost_step k n d (L:k<n) (D:Nat.divide (pow d) (count n k)) (H:~hit k n) :
    3*pow d <= count n k.
Proof.
  destruct D as [q E]. pose proof (positive_count n k) as Q.
  assert (q<>1).
  { intro V. apply H,paid. split;[exact L|exists d;nia]. }
  assert (q<>2).
  { intro V. apply H,paid. split;[exact L|exists (S d)].
    change (count n k=2*pow d). nia. }
  nia.
Qed.
Theorem two_bits k u (P:0<k) (L:k<u) (H:~hit k (jump k u)) :
  size u k+2<=size (jump k u) k.
Proof.
  pose proof (bounds _ u P) as G.
  pose proof (cost_step k _ _ ltac:(exact (Nat.lt_le_trans _ _ _ L G)) (entry k u P) H).
  destruct (le_dec (size u k+2) (size (jump k u) k));[assumption|exfalso].
  assert (A:count (jump k u) k<=pow (S (size u k))) by (apply fits;lia).
  change (count (jump k u) k<=2*pow (size u k)) in A. pose proof (power (size u k));lia.
Qed.

Lemma climb k u t (P:0<k) (L:k<u) (H:~hit k (walk k u t)) :
   size u k + 2*t <= size (walk k u t) k.
Proof.
  induction t as [|t I];[cbn;lia|]. cbn [walk] in *.
  pose proof (grows _ u t P).
  pose proof (two_bits _ (walk k u t) P ltac:(lia) H).
  assert (J:~hit k (walk k u t)).
  { intro A. apply H. now rewrite (proj2 (fixed k (walk k u t) P ltac:(lia)) A). }
  specialize (I J);lia.
Qed.

Lemma earliest k u t (P:0<k) (H:hit k (walk k u t)) : first_hit k u (walk k u t).
Proof. split;[now apply grows|split;[exact H|intros;now apply before_hit]]. Qed.

Theorem complete k u z (P:0<k) (L:k<u) (U:u<=z) :
  found k u z <-> walk k u (z-u+1)<=z.
Proof.
  split.
  - intros (n&A&H). pose proof (before_hit _ u n (z-u+1) P ltac:(lia) H). lia.
  - intro W. exists (walk k u (z-u+1)). pose proof (grows _ u (z-u+1) P).
    split;[lia|]. destruct (advance _ _ (z-u+1) P L);[assumption|lia].
Qed.

Theorem shortcut k u z t (P:0<k) (L:k<u) (T:size z k<size u k+2*t) :
   walk k u t<=z -> first_hit k u (walk k u t).
Proof.
  intro W. apply earliest;[exact P|].
  destruct (Nat.eq_dec (jump k (walk k u t)) (walk k u t)) as [E|E].
  - pose proof (grows _ u t P). apply (fixed k (walk k u t) P ltac:(lia)). exact E.
  - exfalso. pose proof (grows _ u t P).
    pose proof (inside k _ _ W). pose proof (climb _ _ t P L) as C.
    assert (J:~hit k (walk k u t)) by (intro A;apply E;now apply (fixed k (walk k u t) P ltac:(lia))).
    specialize (C J). lia.
Qed.

Lemma budget_high k u z : size z k<size u k+2*budget k u z.
Proof.
  unfold budget. set (d:=size z k-size u k).
  pose proof (Nat.div_mod d 2 ltac:(lia)). pose proof (Nat.mod_upper_bound d 2 ltac:(lia)).
  unfold d in *. lia.
Qed.

Theorem fast k u z (P:0<k) (L:k<u) :
   found k u z <-> walk k u (budget k u z)<=z.
Proof.
  split.
  - intros (n&A&H). pose proof (before_hit _ u n (budget k u z) P ltac:(lia) H). lia.
  - intro W. destruct (shortcut _ _ _ _ P L (budget_high k u z) W) as [G [H _]].
    exists (walk k u (budget k u z)). split;[lia|assumption].
Qed.

Theorem stop m u (P:0<m) (L:OddStop.cap m<=jump (2*m+1) u) :
  forall n,u<=n -> ~hit (2*m+1) n.
Proof.
  intros n G H. pose proof (no_skip (2*m+1) _ _ ltac:(lia) G H).
  pose proof (OddStop.covered _ _ P (proj1 (paid _ _) H)) as D.
  pose proof (Nat.divide_pos_le _ _ (OddStop.cap_pos m) D). lia.
Qed.

(* Do not calculate a new period after crossing the interval end. *)
Fixpoint bounded k u z t :=
  match t with
  | O=>u
  | S i=>let v:=bounded k u z i in if Nat.leb v z then jump k v else v
  end.
Definition answer k u z := bounded k u z (budget k u z).

Theorem limited k u z t (P:0<k) (L:u<=z) :
   bounded k u z t < z+ShiftedRow.span_at k (size z k).
Proof.
  unfold ShiftedRow.span_at. induction t as [|t ih];cbn [bounded].
  - pose proof (power (Nat.log2 k+size z k));lia.
  - destruct (Nat.leb_spec (bounded k u z t) z) as [H|H];[|exact ih].
    pose proof (inside k _ _ H) as E.
    pose proof (OddArithmetic.mono (Nat.log2 k+size (bounded k u z t) k)
      (Nat.log2 k+size z k) ltac:(lia)) as D.
    pose proof (proj2 (proj1 (jump_spec k (bounded k u z t) P))) as T.
    unfold ShiftedRow.span_at,pow in *. unfold OddArithmetic.power in D. lia.
Qed.

Lemma bounded_spec k u z t (P:0<k) :
  bounded k u z t=walk k u t \/ z<bounded k u z t<=walk k u t.
Proof.
  induction t as [|t ih];[now left|]. cbn [bounded walk].
  pose proof (bounds _ (walk k u t) P) as V.
  destruct (Nat.leb_spec (bounded k u z t) z) as [H|H].
  - left. f_equal;lia.
  - right;lia.
Qed.

Theorem answer_spec k u z (P:0<k) (L:k<u) :
  (found k u z <-> answer k u z<=z) /\
  (answer k u z<=z -> first_hit k u (answer k u z)).
Proof.
  unfold answer. pose proof (bounded_spec k u z (budget k u z) P) as B.
  split;[rewrite (fast k u z P L);lia|]. intro W.
  assert (E:bounded k u z (budget k u z)=walk k u (budget k u z)) by lia.
  rewrite E in W |- *. exact (shortcut _ _ _ _ P L (budget_high k u z) W).
Qed.

(* Printing a large jump need not build its unary representation. *)
Lemma binary_output k u (P:0<k) (L:k<u) :
    jumpZ k (Z.of_nat u)=Z.of_nat (jump k u).
Proof.
  pose proof (bounds _ u P) as H. unfold jump in *.
  destruct (Z_le_gt_dec 0 (jumpZ k (Z.of_nat u))) as [A|A].
  - now rewrite Z2Nat.id.
  - assert (Z.to_nat (jumpZ k (Z.of_nat u))=0) by lia. lia.
Qed.

From Stdlib Require Import ZArith Arith Lia.
Require Import LampClock.
Open Scope Z_scope.

Definition agree x y t := forall i:Z, 0<=i<t -> (on (x+i) <-> on (y+i)).

Lemma add_cancel p x y i (P:p<>0) :
  (x+i) mod p=(y+i) mod p -> x mod p=y mod p.
Proof.
  intro E. rewrite !Z.mod_eq in E by assumption.
  replace x with (y+((x+i)/p-(y+i)/p)*p) at 1 by nia.
  apply Z_mod_plus_full.
Qed.

Lemma aim n x : (n+(x-n mod 16384)) mod 16384=x mod 16384.
Proof.
  rewrite <- (push 16384 n (x-n mod 16384) ltac:(lia)).
  f_equal;ring.
Qed.

Theorem phase u v t (W:13313<=t) (H:agree u v t) : u mod 16384=v mod 16384.
Proof.
  assert (tr:forall i d,0<=i -> 0<=d -> i+d<t ->
    on (u+i) /\ on (u+i+d) -> on (v+i) /\ on (v+i+d)).
  { intros i d L A B [X Y]. split;[apply (proj1 (H i ltac:(lia)));assumption|].
    rewrite <-Z.add_assoc in Y |- *. exact (proj1 (H (i+d) ltac:(lia)) Y). }
  assert (f:forall i,0<=i -> i+17<t -> (u+i) mod 16384=12 -> u mod 16384=v mod 16384).
  { intros i L B E. apply (add_cancel 16384 u v i ltac:(lia)).
    rewrite E. symmetry. apply (proj1 (tag17 _)).
    exact (tr i 17 L ltac:(lia) B (proj2 (tag17 _) E)). }
  assert (g:forall i,0<=i -> i+3<t -> (u+i) mod 16384=8203 -> u mod 16384=v mod 16384).
  { intros i L B E. apply (add_cancel 16384 u v i ltac:(lia)).
    rewrite E. symmetry. apply (proj1 (tag3 _)).
    exact (tr i 3 L ltac:(lia) B (proj2 (tag3 _) E)). }
  pose proof (Z.mod_pos_bound u 16384 ltac:(lia)).
  destruct (Z_le_gt_dec (u mod 16384) 12).
  - apply (f (12-u mod 16384));[lia|lia|apply aim].
  - destruct (Z_le_gt_dec (u mod 16384) 8203).
    + apply (g (8203-u mod 16384));[lia|lia|apply aim].
    + apply (f (16396-u mod 16384));[lia|lia|apply aim].
Qed.

Lemma orient u v (H:u mod 16384=v mod 16384) :
    u mod 32768=v mod 32768 \/ (u+16384) mod 32768=v mod 32768.
Proof.
  destruct (halves u) as [A|A],(halves v) as [B|B];try (left;lia).
  - right. rewrite <- (push 32768 _ _ ltac:(lia)),A,H,B. apply Z.mod_small.
    pose proof (Z.mod_pos_bound v 16384 ltac:(lia)). lia.
  - right. rewrite <- (push 32768 _ _ ltac:(lia)),A,H,B.
    replace (v mod 16384+16384+16384) with (v mod 16384+1*32768) by ring.
    rewrite Z_mod_plus_full. apply Z.mod_small. pose proof (Z.mod_pos_bound v 16384 ltac:(lia)). lia.
Qed.

Lemma witness u t (W:13313<=t) :
   exists i,0<=i<t /\ ((u+i) mod 16384=10248 \/ (u+i) mod 16384=13319).
Proof.
  pose proof (Z.mod_pos_bound u 16384 ltac:(lia)).
  destruct (Z_le_gt_dec (u mod 16384) 10248).
  - exists (10248-u mod 16384). split;[lia|left;apply aim].
  - destruct (Z_le_gt_dec (u mod 16384) 13319).
    + exists (13319-u mod 16384). split;[lia|right;apply aim].
    + exists (26632-u mod 16384). split;[lia|left;apply aim].
Qed.

Lemma complete u v t (W:13313<=t) (H:agree u v t) : u mod 32768=v mod 32768.
Proof.
  destruct (orient _ _ (phase _ _ _ W H)) as [D|D];[assumption|].
  destruct (witness u t W) as (i&I&X). exfalso. apply (proj1 (opposite (u+i)));[|exact X].
  transitivity (on (v+i));[exact (H i I)|]. symmetry. apply congr.
  replace (u+i+16384) with (u+16384+i) by ring.
  rewrite <- (push 32768 (u+16384) i ltac:(lia)),D,push by lia. reflexivity.
Qed.

Lemma tie : agree 13320 29704 13312.
Proof.
  intros i I. replace (29704+i) with (13320+i+16384) by ring.
  apply opposite. destruct (Z_lt_ge_dec (13320+i) 16384).
  - rewrite Z.mod_small by lia. lia.
  - replace ((13320+i) mod 16384) with (13320+i-16384)
      by (apply (Z.mod_unique _ _ 1);lia). lia.
Qed.

Definition sameRead u v (t:nat) :=
  forall i:nat,(i<t)%nat -> (flash (u+i)%nat <-> flash (v+i)%nat).
Definition tells t :=
  forall u v, sameRead u v t <-> (u mod PriceKit.span 14 12 = v mod PriceKit.span 14 12)%nat.

Lemma transfer u v t : sameRead u v t <-> agree (Z.of_nat u) (Z.of_nat v) (Z.of_nat t).
Proof.
  split.
  - intros H i I. pose proof (H (Z.to_nat i) ltac:(lia)) as E.
    rewrite !read,!Nat2Z.inj_add,Z2Nat.id in E by lia. exact E.
  - intros H i I. rewrite !read,!Nat2Z.inj_add. apply H;lia.
Qed.
Lemma scale u v : (u mod PriceKit.span 14 12=v mod PriceKit.span 14 12)%nat <->
   Z.of_nat u mod 32768=Z.of_nat v mod 32768.
Proof.
  pose proof (Nat2Z.inj_iff (u mod PriceKit.span 14 12) (v mod PriceKit.span 14 12)) as E.
  rewrite !Nat2Z.inj_mod in E. exact (iff_sym E).
Qed.
Lemma exact_window t : tells t <-> (13*1024+1<=t)%nat.
Proof.
  split.
  - intro H. destruct (le_dec (13*1024+1) t) as [Y|Y];[assumption|exfalso].
    pose proof (H (Z.to_nat 13320) (Z.to_nat 29704)) as E.
    rewrite scale,transfer,!Z2Nat.id in E by lia.
    assert (D:agree 13320 29704 (Z.of_nat t)).
    { intros i I. apply tie;lia. }
    apply E in D. discriminate.
  - intros L u v. rewrite scale,transfer. split.
    + apply complete;lia.
    + intros H i I. apply congr.
      rewrite <- (push 32768 _ _ ltac:(lia)),H,push by lia. reflexivity.
Qed.

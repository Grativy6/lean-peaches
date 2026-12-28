From Stdlib Require Import Arith List Lia.
Require Import WidthCounts Suffixes Moves46 Echo46 Compare46 OnlyTen.
Require RowScale.
Open Scope nat_scope.

Definition visible d w N r := exists n,
  (N<=n /\ Nat.divide (2^d) (RowScale.ways n 46)) /\ n mod 2^w=r.

Definition guard N w r := forall d e t,8<=d -> d<e ->
   ((rows d (d-1+t)=rows e (e-1+t) /\ ~visible d w N r) <-> 12<=d).

Theorem repair N : guard N 6 10.
Proof.
  intros d e t h u. rewrite repeat_iff by lia.
  change ((12<=d \/ d=9 /\ e=11) /\ ~present d N 10 <-> 12<=d).
  rewrite ten. lia.
Qed.

Lemma stable d e w N r : d<=e -> rows d w=rows e w ->
    visible d w N r -> visible e w N r.
Proof.
  intros p same.
  destruct (listed _ _ _ (proj2 (meaning d w N _) eq_refl)) as [xs [X [DX IX]]].
  destruct (listed _ _ _ (proj2 (meaning e w N _) eq_refl)) as [ys [Y [DY IY]]].
  assert (B:incl ys xs).
  { intros z M. apply IX. apply IY in M. destruct M as [n [[u v] q]].
    exists n. split;[split;[exact u|]|exact q]. eapply Nat.divide_trans;[|exact v].
    exists (2^(e-d)). rewrite <-Nat.pow_add_r. f_equal;lia. }
  intro H. apply IY. destruct (in_dec Nat.eq_dec r ys) as [a|a];[assumption|].
  assert (A:NoDup (r::ys)) by (constructor;assumption).
  assert (C:incl (r::ys) xs).
  { intros z [<-|M];[now apply IX|exact (B _ M)]. }
  pose proof (NoDup_incl_length A C). cbn [length] in *. lia.
Qed.

Lemma identical w : w<=6 -> rows 11 w=rows 12 w.
Proof.
  assert (c:forallb (fun j=>rows 11 j=?rows 12 j) (seq 0 7)=true) by (vm_compute; reflexivity).
  intro h. apply Nat.eqb_eq. apply (proj1 (forallb_forall _ _) c). apply in_seq;lia.
Qed.

Theorem unique_guard w N r : w<=6 -> (guard N w r <-> w=6 /\ r=10).
Proof.
  intro h. split;[|intros [-> ->];apply repair].
  intro ok. pose proof (proj2 (ok 12 13 0 ltac:(lia) ltac:(lia)) ltac:(lia)) as z.
  assert (absent : ~visible 11 w N r).
  { intro b. apply (proj2 z). apply (stable _ _ _ _ _ (le_S _ _ (le_n _)) (identical w h)). exact b. }
  assert (old : visible 9 w N r).
  { destruct (listed _ _ _ (proj2 (meaning 9 w N _) eq_refl)) as [xs [_ [_ IX]]].
    destruct (in_dec Nat.eq_dec r xs) as [a|a];[now apply IX|].
    assert (no:~visible 9 w N r) by (intro H;apply a;now apply IX).
    assert (echo:rows 9 (9-1+0)=rows 11 (11-1+0)) by (rewrite repeat_iff by lia;lia).
    pose proof (proj1 (ok 9 11 0 ltac:(lia) ltac:(lia)) (conj echo no)). lia. }
  destruct (Nat.eq_dec w 6).
  - subst. split;[reflexivity|]. apply (proj1 (only_ten N r)). now split.
  - exfalso. apply absent. apply (stable 9 11 w N r);[lia|apply match_all;lia|assumption].
Qed.

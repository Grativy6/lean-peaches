From Stdlib Require Import Arith List Lia.
Require Import WidthCounts Suffixes Moves46 Echo46 Compare46 OnlyTen OneQuery.
Require RowScale.
Open Scope nat_scope.

Definition inspect (f:nat->nat->nat) N w r := forall d e t,8<=d -> d<e ->
    ((rows d (d-1+t)=rows e (e-1+t) /\ ~visible (f d e) w N r) <-> 12<=d).
Definition afterTest := inspect (fun d e=>e).

Lemma monotone d e w N r : d<=e -> visible e w N r -> visible d w N r.
Proof.
  intros h [n [[p [v H]] q]]. exists n. split;[split;[assumption|]|exact q].
  exists (v*2^(e-d)). rewrite H,<-Nat.mul_assoc.
  f_equal. rewrite <-Nat.pow_add_r. f_equal;lia.
Qed.

Theorem criteria (f:nat->nat->nat) N w r :
   (forall d e, 12<=d -> d<e -> f 12 13<=f d e) ->
   (inspect f N w r <-> visible (f 9 11) w N r /\ ~visible (f 12 13) w N r).
Proof.
  intro m. split.
  - intro ok. split;[|exact (proj2 (proj2 (ok 12 13 0 ltac:(lia) ltac:(lia)) ltac:(lia)))].
    destruct (listed _ _ _ (proj2 (meaning (f 9 11) w N _) eq_refl)) as [xs [_ [_ IX]]].
    destruct (in_dec Nat.eq_dec r xs) as [a|a];[now apply IX|].
    assert (no:~visible (f 9 11) w N r) by (intro H;apply a;now apply IX).
    assert (echo:rows 9 (9-1+0)=rows 11 (11-1+0)) by (rewrite repeat_iff by lia;lia).
    pose proof (proj1 (ok 9 11 0 ltac:(lia) ltac:(lia)) (conj echo no)). lia.
  - intros [yes no] d e t hd u. rewrite repeat_iff by lia. split.
    + intros [[h|[-> ->]] y];[assumption|contradiction].
    + intro h. split;[left;assumption|]. intro V. apply no. exact (monotone _ _ _ _ _ (m d e h u) V).
Qed.
Theorem earlier N w r : guard N w r <-> visible 9 w N r /\ ~visible 12 w N r.
Proof. exact (criteria (fun d e=>d) N w r (fun _ _ h _ => h)). Qed.
Theorem later_test N w r : afterTest N w r <-> visible 11 w N r /\ ~visible 13 w N r.
Proof. apply (criteria (fun d e=>e)). intros;cbn;lia. Qed.

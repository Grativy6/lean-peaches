From Stdlib Require Import Arith List Lia.
Require Import FineCells Read46 AllLifts AllEndings Table46 OneSided.
Require RowScale FalseRows.
Open Scope nat_scope.

Definition exactAt n d := RowScale.ways n 46 mod 2^(d+1)=2^d.
Definition openAt n w := forall d N, family 46 w d N (n mod 2^w).

Lemma exact_div n d : exactAt n d -> Nat.divide (2^d) (RowScale.ways n 46).
Proof. intro h. apply divisible,down. exact h. Qed.

Lemma strict n d : exactAt n d -> Nat.divide (2^(d+1)) (RowScale.ways n 46) -> False.
Proof.
  unfold exactAt. rewrite <-divisible. pose proof (pos d). congruence || lia.
Qed.

Theorem next r v n t y : cell r v -> n mod 2^13=r -> exactAt n (v+t) ->
    n mod 2^(13+t)=y mod 2^(13+t) ->
    (exactAt y (v+t) <-> n mod 2^(13+t+1)=y mod 2^(13+t+1)).
Proof.
  intros c a h same.
  assert (b:y mod 2^13=r).
  { rewrite <-a. symmetry. exact (compare_low 13 (13+t) n y ltac:(lia) same). }
  pose proof (translated _ _ c _ _ a b (t+1)) as E.
  rewrite !Nat.add_assoc in E. unfold exactAt in *.
  rewrite <-E,h. split;apply eq_sym.
Qed.

Lemma weaker a b n : a<=b -> Nat.divide (2^b) n -> Nat.divide (2^a) n.
Proof.
  intros h [j e]. exists (j*2^(b-a)). rewrite e,<-Nat.mul_assoc,<-Nat.pow_add_r.
  f_equal;f_equal;lia.
Qed.

Theorem boundary r v n t : cell r v -> n mod 2^13=r -> exactAt n (v+t) ->
   forall w,openAt n w <-> w<=13+t.
Proof.
  intros c a h w. split.
  - intro go. destruct (le_dec w (13+t)) as [l|l];[assumption|].
    pose proof (proj1 (family_iff 46 ltac:(lia) _ _ _ _) (go (v+t+1) 0)) as H.
    destruct H as [z [_ [deep e]]]. exfalso. refine (strict z (v+t) _ deep).
    apply (proj2 (next _ _ n t z c a h ltac:(apply (compare_low _ w);[lia|now symmetry]))).
    apply (compare_low _ w);[lia|now symmetry].
  - intros l d N. apply (proj2 (family_iff 46 ltac:(lia) _ _ _ _)).
    destruct (reached _ _ c (t+d)) as [x p].
    pose proof (weaker (v+t) (v+(t+d)) _ ltac:(lia) p) as ad.
    assert (eq:n mod 2^(13+t)=address r x mod 2^(13+t)).
    { apply (proj1 (translated _ _ c _ _ a (low _ _ c x) t)).
      transitivity 0; [apply divisible;now apply exact_div|symmetry;now apply divisible]. }
    exists (address r x). split;[lia|]. split.
    + exact (weaker d (v+(t+d)) _ ltac:(lia) p).
    + symmetry. apply (compare_low _ (13+t));assumption.
Qed.

Lemma later_false n d y : exactAt n d -> exactAt y d -> n<y ->
    forall p, RowScale.ways y 46<>2^p.
Proof.
  intros h q l p e.
  pose proof (FalseRows.above 46 n ltac:(lia)).
  pose proof (Nat.divide_pos_le _ (RowScale.ways n 46) ltac:(lia) (exact_div n d h)) as a.
  pose proof (increases 46 ltac:(lia) _ _ l) as b.
  assert (d<p) by (apply (proj2 (Nat.pow_lt_mono_r_iff 2 d p ltac:(lia)));lia).
  apply (strict y d q). rewrite e. apply (weaker (d+1) p);[lia|apply Nat.divide_refl].
Qed.

Theorem freeze r v n t y : cell r v -> n mod 2^13=r -> exactAt n (v+t) ->
   n<y -> n mod 2^(13+t+1)=y mod 2^(13+t+1) -> forall p,RowScale.ways y 46<>2^p.
Proof.
  intros c a h l same. refine (later_false n (v+t) y h _ l).
  exact (proj2 (next _ _ _ _ _ c a h (compare_low (13+t) (13+t+1) n y ltac:(lia) same)) same).
Qed.

Theorem after_sixteen n d : 16<=d -> exactAt n d ->
   exists v, cell (n mod 2^13) v /\ v<=d /\ forall w, openAt n w <-> w<=13+(d-v).
Proof.
  intros size h. destruct (deep_cell n (weaker _ _ _ size (exact_div n d h))) as [v c].
  pose proof (proj1 (proj2 (unpack _ _ c))) as b.
  assert (a:exactAt n (v+(d-v))) by (replace (v+(d-v)) with d by lia;exact h).
  exists v. split;[assumption|]. split;[lia|]. exact (boundary _ _ _ _ c eq_refl a).
Qed.

Lemma middle k : RowScale.ways (2*k+1) k=2^(2*k).
Proof.
  pose proof (RowScale.complement (2*k+1) k k ltac:(lia)) as e.
  unfold OddArithmetic.power in e. rewrite Nat.pow_add_r in e. change (2^1) with 2 in e. lia.
Qed.
Lemma middle_exact k n d : n=2*k+1 -> d=2*k -> RowScale.ways n k mod 2^(d+1)=2^d.
Proof.
  intros -> ->. rewrite middle. apply Nat.mod_small. apply Nat.pow_lt_mono_r;lia.
Qed.
Lemma halfway_row : exactAt 93 92.
Proof. exact (middle_exact 46 93 92 eq_refl eq_refl). Qed.
Lemma cell93 : cell (93 mod 2^13) 15.
Proof. vm_compute;tauto. Qed.

Theorem limit93 w : openAt 93 w <-> w<=90.
Proof. exact (boundary _ 15 93 77 cell93 eq_refl halfway_row w). Qed.
Theorem lock93 y : 93<y -> 93 mod 2^91=y mod 2^91 -> forall p,RowScale.ways y 46<>2^p.
Proof. exact (freeze _ 15 93 77 y cell93 eq_refl halfway_row). Qed.

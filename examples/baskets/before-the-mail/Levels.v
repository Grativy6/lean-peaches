From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom Twice Shadow.

Definition Second : nat -> Row -> Row :=
fun m r => Sheet lit m r
.

Definition CopyAt : nat -> nat -> Row -> nat :=
fun n m r => hits (Second m r) (times m n)
.

Definition Tier : nat -> nat -> nat -> nat :=
fun m c k => times m (times (minus c k) (successor (addN c k)))
.

Definition TierLaw : Prop :=
allN (fun m => allN (fun c => allN (fun k => implies (ltN k c)
  (both (has (Tier m c k) (Strip lit m (addN c c)))
    (eqN (addN (Tier m c k) (times m (times k (successor k)))) (Crown m c one))))))
.

Definition MinimumLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => allN (fun a => implies (Close m r (times m two) t) (implies (has a r) (leN four a))))))
.

Definition WindowLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => allN (fun c => implies (Close m r (times m two) t)
  (implies (eqN (high r) (addN c c)) (implies (leN two c)
    (both (eqN (high (Second m r)) (Crown m c one))
      (allN (fun k => implies (ltN k c) (has (Tier m c k) (Second (times m two) t)))))))))))
.

Definition CeilingLaw : Prop :=
allN (fun m => allRows (fun r => implies (RangeOK lit m r) (implies (leN (high r) three)
  (eqN (CopyAt three m r) (times two (CopyAt four m r))))))
.

Definition FourLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Close m r (times m two) t)
   (implies (eqN (high r) four) (deny (leN (high t) three))))))
.

Lemma top_mem m r (ok:Tallied m r) : In (high r) r.
Proof. apply high_in. assert (3<=length r) by exact (proj2 ok). lia. Qed.

Lemma attends m r (ok:Tallied m r) : Admits m r (Second m r).
Proof.
  split;[exact (proj1 ok)|]. split;[|apply Permutation_refl].
  assert (3<=length r) by exact (proj2 ok). change (0<length r). lia.
Qed.

Theorem tier_law : TierLaw.
Proof.
  intros m c k h. change (k<c) in h. split.
  - apply (proj2 (value_law _ _ _)). exists (c-k-1). split.
    + unfold ltN,addN. lia.
    + unfold eqN,Weight,Tier,successor,times,minus,addN.
      replace (S (c-k-1)) with (c-k) by lia.
      replace (c+c-(c-k-1)) with (S (c+k)) by lia. reflexivity.
  - change (m*((c-k)*S(c+k))+m*(k*S k)=m*(c*(c+1))).
    rewrite <- Nat.mul_add_distr_l. f_equal. rewrite Nat.mul_sub_distr_r. nia.
Qed.

Theorem minimum_law : MinimumLaw.
Proof.
  intros m r t a h mem. assert (hm:0<m) by exact (proj1 (proj1 (proj1 h))).
  pose proof (proj2 (carry_law m r t a h mem) (m*a)
    (foot_law true m a (proj1 (proj2 (proj1 (proj1 h)) a mem)))) as s.
  unfold has,Sheet,useAll in s. apply in_flat_map in s. destruct s as [b [hb x]].
  pose proof (proj2 (proj1 (proj1 (proj2 h))) _ hb) as pb.
  assert (le:m*2*b<=m*a) by exact (least_law true (m*2) b _ pb x).
  assert (lo:2<=b) by exact (proj1 pb). change (4<=a). nia.
Qed.

Theorem window_law : WindowLaw.
Proof.
  intros m r t c h e hc.
  change (high r=c+c) in e.
  assert (p:high r=Span c 1) by (unfold Span,minus,addN,one;lia).
  assert (f:In (c+c) r) by (rewrite <- e;exact (top_mem m r (proj1 h))).
  split.
  - exact (proj1 (proj1 (peak_law m _ _ c 1 (attends m r (proj1 h)) hc (Nat.le_refl _) p))).
  - intros k hk. exact (proj2 (carry_law _ _ _ _ h f) _ (proj1 (tier_law m c k hk))).
Qed.

Theorem ceiling_law : CeilingLaw.
Proof.
  intros m r f h. assert (hm:0<m) by exact (proj1 f).
  pose proof (proj1 (high_iff r 3) h) as lim. clear h.
  change (hits (Sheet true m r) (m*3)=2*hits (Sheet true m r) (m*4)).
  induction r as [|a t ih];[reflexivity|].
  assert (lo:2<=a) by exact (proj1 (proj2 f _ (in_eq _ _))).
  pose proof (lim _ (in_eq _ _)) as hi.
  specialize (ih (conj (proj1 f) (fun b hb=>proj2 f b (or_intror hb))) (fun b hb=>lim b (or_intror hb))).
  assert (s:hits (Strip true m a) (m*3)=2*hits (Strip true m a) (m*4)).
  { assert (a=2 \/ a=3) by lia.
    destruct H as [e|e];subst a;
     [rewrite (eq_refl _ : Strip true m 2=[m*2;m*2])|
      rewrite (eq_refl _ : Strip true m 3=[m*3;m*4;m*3])];
     unfold hits;cbn [count_occ];repeat match goal with
      | |- context[if Nat.eq_dec ?x ?y then _ else _] => destruct (Nat.eq_dec x y);try lia
      end;lia. }
  rewrite (eq_refl _ : Sheet true m (a::t)=Strip true m a++Sheet true m t).
  rewrite !hits_app. lia.
Qed.

Lemma all_four m r (h:forall a:nat,In a r->a=4) : 2*length r<=CopyAt 6 m r.
Proof.
  change (2*length r<=hits (Sheet true m r) (m*6)).
  induction r as [|a t ih];[apply Nat.le_refl|].
  specialize (ih (fun x hx=>h x (or_intror hx))).
  assert (p:2<=hits (Strip true m a) (m*6)).
  { rewrite (h a (in_eq _ _)),(eq_refl _ : Strip true m 4=[m*4;m*6;m*6;m*4]).
    unfold hits. cbn [count_occ]. destruct (Nat.eq_dec (m*4) (m*6)),(Nat.eq_dec (m*6) (m*6));lia. }
  rewrite (eq_refl _ : Sheet true m (a::t)=Strip true m a++Sheet true m t),hits_app.
  cbn [length]. lia.
Qed.

Theorem four_law : FourLaw.
Proof.
  intros m r t h hr ht. assert (hm:0<m) by exact (proj1 (proj1 (proj1 h))).
  assert (top:high (Sheet true m r)=m*6) by exact (proj1 (window_law m r t 2 h hr (Nat.le_refl _))).
  assert (ne:hits (Sheet true m r) (m*8)=0).
  { apply hit_none. intro z. pose proof (upper _ _ z). lia. }
  assert (many:2*length r<=hits (Sheet true m r) (m*6)).
  { apply all_four. intros a ha. apply Nat.le_antisymm;[|exact (minimum_law _ _ _ _ h ha)].
    change (high r=4) in hr. pose proof (upper _ _ ha). lia. }
  assert (l:3<=length r) by exact (proj2 (proj1 h)).
  assert (e:hits (Sheet true (m*2) t) ((m*2)*3)=2*hits (Sheet true (m*2) t) ((m*2)*4))
     by exact (ceiling_law _ _ (proj1 (proj1 (proj2 h))) ht).
  rewrite <- !Nat.mul_assoc in e.
  change (hits (Sheet true (m*2) t) (m*6)=2*hits (Sheet true (m*2) t) (m*8)) in e.
  assert (k:hits (Sheet true m r) (m*6)<=hits (Sheet true (m*2) t) (m*6)+1)
     by exact (visit_law _ _ _ _ (proj2 (proj2 h))).
  assert (j:hits (Sheet true (m*2) t) (m*8)<=hits (Sheet true m r) (m*8)+1)
     by exact (visit_law _ _ _ _ (reverse_law _ _ _ (proj2 (proj2 h)))).
  lia.
Qed.

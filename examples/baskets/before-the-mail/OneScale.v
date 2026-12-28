From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom Twice Shadow Levels.

Definition Trapped : nat -> Row -> Row -> nat -> nat -> nat -> Prop :=
fun m r t c d p => both (Close m r (times m two) t)
 (both (leN two c) (both (leN two d) (both (leN p one)
   (both (eqN (high r) (addN c c)) (eqN (high t) (Span d p))))))
.

Definition DecomposeLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Close m r (times m two) t)
  (someN (fun c => someN (fun d => someN (fun p => Trapped m r t c d p)))))))
.

Definition GapLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => allN (fun c => allN (fun d => allN (fun k => implies (Trapped m r t c d k)
  (both (eqN k zero) (either (eqN (Crown m c one) (Crown (times m two) d zero))
   (eqN (addN (Crown m c one) (times m two)) (Crown (times m two) d zero)))) ))))))
.

Definition PreventLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => deny (Close m r (times m two) t))))
.

Definition OneScaleLaw : Prop :=
allN (fun m => allRows (fun r => allN (fun n => allRows (fun t => implies (Close m r n t) (eqN m n)))))
.

Theorem decompose_law : DecomposeLaw.
Proof.
  intros m r t h.
  pose proof (top_mem m r (proj1 h)) as ar.
  destruct (proj1 (carry_law m r t (high r) h ar)) as [c e].
  change (high r=c+c) in e.
  assert (lo:4<=high r) by exact (minimum_law m r t (high r) h ar).
  assert (hc:2<=c) by lia.
  assert (ht:2<=high t) by exact (proj1 (proj2 (proj1 (proj1 (proj2 h))) _ (top_mem _ _ (proj1 (proj2 h))))).
  assert (u:3<=high t).
  { destruct (Nat.eq_dec (high t) 2)as [s|s];[|lia].
    assert (flat:high (Second (m*2) t)=m*2*2) by exact
      (proj1 (flat_law (m*2) t _ (attends _ _ (proj1 (proj2 h))) s)).
    pose proof (proj2 (window_law m r t c h e hc) 0 ltac:(change (0<c);lia)) as present.
    pose proof (upper (Second (m*2) t) _ present) as b.
    change (m*((c-0)*S (c+0))<=high (Second (m*2) t)) in b.
    assert (hm:0<m) by exact (proj1 (proj1 (proj1 h))).
    assert (6<=(c-0)*S (c+0)) by nia. nia. }
  set (d:=(high t+1)/2). set (p:=high t+1-2*d).
  exists c,d,p. split;[exact h|]. split;[exact hc|].
  pose proof (mod2 (high t+1)).
  unfold d,p,Span,eqN,both,leN,addN,minus,two,one. unfold d. lia.
Qed.

Lemma second_upper x v (mem:In x v) (l:x<high v) :
 x<=below v (high v).
Proof. apply upper,filter_In. split;[exact mem|]. now apply Nat.ltb_lt. Qed.

Theorem gap_law : GapLaw.
Proof.
  intros m r t c d p [h [hc [hd [hp [e s]]]]].
  assert (hm:0<m) by exact (proj1 (proj1 (proj1 h))).
  destruct (window_law _ _ _ _ h e hc)as [aa carry].
  destruct (peak_law (m*2) t _ d p (attends _ _ (proj1 (proj2 h))) hd hp s) as [[bb dd] [top nx]].
  set (U:=Second m r). set (V:=Second (m*2) t).
  set (H:=Crown m c 1). set (K:=Crown (m*2) d p). set (J:=Shelf (m*2) d p).
  change (high U=H) in aa. change (high V=K)in bb. change (below V (high V)=J) in dd.
  change (hits V K=S p*hits t (Span d p)) in top.
  change (2*hits t (Span d p)<=hits V J) in nx.
  assert (occ:0<hits t (Span d p)).
  { apply hit_yes. change (high t=Span d p)in s. rewrite <- s. exact (top_mem _ _ (proj1 (proj2 h))). }
  assert (rev:Near 1 V U) by exact (reverse_law _ _ _ (proj2 (proj2 h))).
  assert (j:J<=H) by (rewrite <- aa;apply upper;apply (persist V U J rev);lia).
  change (2<=c) in hc. change (2<=d) in hd.
  assert (first:In H V).
  { specialize (carry 0 ltac:(change (0<c);lia)).
    unfold Tier,minus,times,successor,addN in carry.
    rewrite Nat.sub_0_r,Nat.add_0_r in carry. replace (S c) with (c+1) in carry by lia. exact carry. }
  assert (second:In (Tier m c 1) V) by exact (carry 1 hc).
  assert (delta:Tier m c 1+m*2=H) by exact (proj2 (tier_law m c 1 hc)).
  assert (hk:H<=K) by (rewrite <- bb;now apply upper).
  assert (z:p=0).
  { destruct (Nat.eq_dec p 0)as [o|o];[exact o|].
    change (p<=1) in hp. assert (pe:p=1)by lia.
    assert (kn:2<=hits V K)by nia.
    assert (ku:K<=H)by (rewrite <- aa;apply upper;exact (persist V U K rev kn)).
    pose proof (second_upper _ _ second ltac:(lia)) as y. rewrite dd in y.
    assert (diff:J=K-m*2*2) by (change (K-m*2*S p=K-m*2*2);now rewrite pe).
    assert (w:4<=d*(d+p))by nia.
    assert (wide:m*2*4<=K) by (unfold K,Crown,addN,times;nia).
    lia. }
  assert (diff:J=K-m*2) by (change (K-m*2*S p=K-m*2);rewrite z;lia).
  assert (ans:H=K \/ H+m*2=K).
  { destruct (Nat.eq_dec H K)as [u|u];[left;exact u|]. right.
    pose proof (second_upper _ _ first ltac:(lia)) as b. rewrite dd in b. lia. }
  split;[exact z|]. subst p. exact ans.
Qed.

Lemma six_or_more c d (hc:2<=c) (hd:2<=d) (h:c*(c+1)=2*(d*d)) : 3<=c /\ 4<=d.
Proof.
  assert (3<=c) by nia. split;[assumption|].
  destruct (Nat.le_gt_cases c 3);nia.
Qed.

Theorem prevent_law : PreventLaw.
Proof.
  intros m r t h.
  destruct (decompose_law _ _ _ h)as [c [d [p ok]]].
  destruct (gap_law _ _ _ _ _ _ ok)as [z g].
  destruct ok as [_ [hc [hd [_ [e s]]]]].
  change (p=0) in z. subst p.
  assert (hm:0<m) by exact (proj1 (proj1 (proj1 h))).
  pose proof (proj2 (window_law m r t c h e hc))as carry.
  change (2<=c) in hc. change (2<=d) in hd.
  destruct g as [same|shift].
  - change (m*(c*(c+1))=m*2*(d*(d+0))) in same. rewrite Nat.add_0_r in same.
    assert (same':c*(c+1)=2*(d*d)).
    { apply Nat.mul_cancel_l with m;[lia|]. rewrite (Nat.mul_assoc m 2 (d*d)). exact same. }
    destruct (six_or_more _ _ hc hd same')as [a b].
    apply (hidden_law m d 3 _ t hm s ltac:(change (2<=3);lia) (Nat.le_refl _) b (carry 2 a)).
    assert (q:Tier m c 2 + m*6=Crown m c 1)by exact (proj2 (tier_law _ _ 2 a)).
    change (Tier m c 2+m*2*3=m*2*(d*(d+0))). rewrite Nat.add_0_r. change (Tier m c 2+m*6=m*(c*(c+1))) in q. lia.
  - assert (hi:2<d).
    { destruct (Nat.eq_dec d 2)as [eq|eq];[|lia]. subst d.
      change (m*(c*(c+1))+m*2=m*2*4) in shift.
      assert (c*(c+1)+2=2*4).
      { apply Nat.mul_cancel_l with m;[lia|]. rewrite Nat.mul_add_distr_l. nia. }
      assert (y:c=2)by nia. subst c.
      apply False_ind. exact (four_law m r t h e ltac:(change (high t=3)in s;change (high t<=3);lia)). }
    apply (hidden_law m d 2 _ t hm s (Nat.le_refl _) ltac:(change (2<=3);lia) hi (carry 1 hc)).
    assert (q:Tier m c 1+m*2=Crown m c 1) by exact (proj2 (tier_law _ _ 1 hc)).
    change (Crown m c 1+m*2=Crown (m*2) d 0) in shift.
    change (Tier m c 1+m*2*2=Crown (m*2) d 0). lia.
Qed.

Theorem one_scale_law : OneScaleLaw.
Proof.
  intros m r n t h. destruct (Nat.lt_trichotomy m n)as [x|[x|x]];[|exact x|].
  - pose proof (Twice.ratio_law _ _ _ _ h x)as e. change (n=m*2)in e. subst n.
    exact (False_ind _ (prevent_law m r t h)).
  - destruct h as [hm [hn p]].
    assert (g:Close n t m r) by (split;[exact hn|split;[exact hm|exact (reverse_law _ _ _ p)]]).
    pose proof (Twice.ratio_law _ _ _ _ g x)as e. change (m=n*2) in e. subst m.
    exact (False_ind _ (prevent_law n t r g)).
Qed.

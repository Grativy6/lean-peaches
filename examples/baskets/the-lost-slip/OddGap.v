From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack.

Definition Balance : nat -> Row -> Prop :=
fun m v => eqN (times two (hits v (times m four)))
  (addN (times two (hits v (times m (successor five)))) (hits v (times m three)))
.

Definition SmallLaw : Prop :=
allN (fun m => allRows (fun r => implies (RangeOK lit m r) (implies (leN (high r) four)
  (Balance m (Sheet lit m r)))))
.

Definition FlatCountLaw : Prop :=
allN (fun m => allRows (fun r => implies (RangeOK lit m r) (implies (leN (high r) two)
  (eqN (hits (Sheet lit m r) (times m two)) (times two (total r))))))
.

Definition UpperLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Contest lit m r t) (implies (ltN (high t) (high r))
    (implies (ltN two (high r)) (eqN (high r) four))))))
.

Definition RightLaw : Prop :=
allN (fun m => Ahead lit m)
.

Definition SecondBagLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (RangeOK lit m r) (implies (RangeOK lit m t)
  (implies (eqN (Keep lit r) (Keep lit t))
    (implies (Near two (Sheet lit m r) (Sheet lit m t)) (sameBag r t)))))))
.

Lemma low_strip (m a:nat) (hm:0<m) (lo:2<=a) (hi:a<=4) :
 Balance m (Strip true m a).
Proof.
  change (2*hits (Strip true m a) (m*4)=
    2*hits (Strip true m a) (m*6)+hits (Strip true m a) (m*3)).
  assert (s2:Strip true m 2=[m*2;m*2]) by reflexivity.
  assert (s3:Strip true m 3=[m*3;m*4;m*3]) by reflexivity.
  assert (s4:Strip true m 4=[m*4;m*6;m*6;m*4]) by reflexivity.
  assert (z:a=2 \/ a=3 \/ a=4) by lia.
  destruct z as [-> | [-> | ->]];rewrite ?s2,?s3,?s4;unfold hits;cbn [count_occ];
    repeat match goal with
      | |- context[if Nat.eq_dec ?x ?y then _ else _] =>
        destruct (Nat.eq_dec x y);try lia
      end;lia.
Qed.

Theorem small_law : SmallLaw.
Proof.
  intros m r ok h. assert (u:forall y,In y r -> y<=4) by (apply high_iff;exact h).
  clear h. induction r as [|a t ih];[reflexivity|].
  pose proof (low_strip m a (proj1 ok) (proj1 (proj2 ok _ (in_eq _ _))) (u _ (in_eq _ _))) as f.
  specialize (ih (conj (proj1 ok) (fun b hb=>proj2 ok b (or_intror hb))) (fun b hb=>u b (or_intror hb))).
  unfold Balance,eqN,times,two,addN,lit in *.
  rewrite (eq_refl (Sheet true m (a::t)) : Sheet true m (a::t)=Strip true m a++Sheet true m t).
  rewrite !hits_app. lia.
Qed.

Theorem flat_count_law : FlatCountLaw.
Proof.
  intros m r ok h. assert (u:forall y,In y r -> y<=2) by (apply high_iff;exact h).
  clear h. induction r as [|a t ih];[reflexivity|].
  specialize (ih (conj (proj1 ok) (fun b hb=>proj2 ok b (or_intror hb))) (fun b hb=>u b (or_intror hb))).
  assert (a=2) by (apply Nat.le_antisymm;[apply u;left;reflexivity|exact (proj1 (proj2 ok _ (in_eq _ _)))]).
  subst a.
  change (hits (Sheet true m t) (m*2)=2*length t) in ih.
  change (hits (m*2::m*2::Sheet true m t) (m*2)=2*S (length t)).
  unfold hits in *. cbn [count_occ]. destruct (Nat.eq_dec (m*2) (m*2));lia.
Qed.

Lemma summits m c p r t (ok:Contest true m r t)
 (gt:high t<high r) (hc:2<=c) (hp:p<=1) (e:high r=Span c p) :
 hits (Sheet true m t) (Crown m c p)=0 /\
 1+p<=hits (Sheet true m r) (Crown m c p) /\
 0<hits (Sheet true m t) (Shelf m c p).
Proof.
  assert (hm:0<m) by exact (proj1 (proj1 ok)).
  assert (lt:Shelf m c p<Crown m c p).
  { pose proof (step_less m c p hm hc hp).
    assert (0<Step m p) by (unfold Step,times,successor;nia).
    unfold Shelf,minus. lia. }
  assert (hr:0<length r) by (destruct r;[change (high t<0) in gt|cbn];lia).
  assert (ar:In (Span c p) r) by (rewrite <- e;apply high_in;exact hr).
  assert (none:hits (Sheet true m t) (Crown m c p)=0).
  { apply hit_none. intro mem. unfold Sheet,useAll in mem. apply in_flat_map in mem.
    destruct mem as [a [ha z]].
    assert (b:a<Span c p) by (pose proof (upper _ _ ha);lia).
    pose proof (proj1 (short_law m c p a _ hm hc hp b z)) as l. unfold leN in l. lia. }
  pose proof (account true m _ r ar (Crown m c p)) as f.
  pose proof (account true m _ r ar (Shelf m c p)) as g.
  destruct (proj2 (block_law m c p hm hc hp)) as [x y].
  pose proof (Overlap.double_law _ _ _ _ _ (Nat.lt_neq _ _ lt) (proj2 (proj2 (proj2 ok)))) as d.
  unfold leN,addN,two,eqN,successor,lit in *. lia.
Qed.

Theorem upper_law : UpperLaw.
Proof.
  intros m r t ok gt lo. change (high t<high r) in gt. change (2<high r) in lo.
  set (c:=(high r+1)/2). set (p:=high r+1-2*c).
  pose proof (mod2 (high r+1)) as md.
  assert (hc:2<=c) by (unfold c;lia).
  assert (hp:p<=1) by (unfold p,c;lia).
  assert (e:high r=Span c p) by (unfold Span,minus,one,addN,p,c;lia).
  pose proof (proj2 (proj2 (summits _ _ _ _ _ ok gt hc hp e))) as g.
  apply hit_yes in g. unfold Sheet,useAll in g. apply in_flat_map in g.
  destruct g as [a [ha z]].
  assert (b:a<Span c p) by (pose proof (upper _ _ ha);lia).
  destruct (proj2 (short_law m c p a _ (proj1 (proj1 ok)) hc hp b z) eq_refl) as [x [y _]].
  unfold eqN,two,one in *. now rewrite e,x,y.
Qed.

Theorem right_law : RightLaw.
Proof.
  intros m r t ok gt. change (high t<high r) in gt.
  assert (hr:0<length r) by (destruct r;[change (high t<0) in gt|cbn];lia).
  assert (lo:2<=high r) by exact (proj1 (proj2 (proj1 ok) _ (high_in r hr))).
  destruct (Nat.eq_dec (high r) 2) as [e|e].
  - assert (shape:t=[]).
    { destruct t as [|a u];[reflexivity|].
      assert (l:2<=a) by exact (proj1 (proj2 (proj1 (proj2 ok)) _ (in_eq _ _))).
      pose proof (upper (a::u) a (in_eq _ _)). lia. }
    subst t.
    assert (p:length r-2*(length r/2)=0) by exact (proj1 (proj2 (proj2 ok))).
    assert (f:hits (Sheet true m r) (m*2)=2*length r) by exact (flat_count_law _ _ (proj1 ok) (ltac:(change (high r<=2);lia))).
    assert (g:hits (Sheet true m r) (m*2)<=0+2) by exact (visit_law _ _ _ (m*2) (proj2 (proj2 (proj2 ok)))).
    pose proof (mod2 (length r)). lia.
  - assert (top:high r=4) by exact (upper_law _ _ _ ok gt ltac:(change (2<high r);lia)).
    pose proof (summits m 2 1 r t ok gt ltac:(lia) ltac:(lia) top) as h.
    assert (a:hits (Sheet true m t) (m*6)=0) by exact (proj1 h).
    assert (b:2<=hits (Sheet true m r) (m*6)) by exact (proj1 (proj2 h)).
    pose proof (small_law m r (proj1 ok) ltac:(change (high r<=4);lia)) as f.
    pose proof (small_law m t (proj1 (proj2 ok)) ltac:(change (high t<=4);lia)) as g.
    assert (hm:0<m) by exact (proj1 (proj1 ok)).
    assert (ne:m*4<>m*6) by lia.
    pose proof (proj2 (proj2 (proj2 ok))) as d.
    pose proof (Overlap.double_law _ _ _ _ _ ne d).
    pose proof (visit_law _ _ _ (m*3) (reverse_law _ _ _ d)).
    unfold Balance,leN,eqN,addN,times,successor,five,four,three,two,lit in *. lia.
Qed.

Theorem second_bag_law : SecondBagLaw.
Proof.
  intros m r t l g e h. apply (tie_law true m r t (right_law _)).
  split;[exact l|]. split;[exact g|]. now split.
Qed.

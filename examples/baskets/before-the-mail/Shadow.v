From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom Twice.

Definition RectangleLaw : Prop :=
allN (fun x => allN (fun y => allN (fun c => allN (fun d => implies (leN (addN x y) (addN c d))
  (implies (leN x c) (implies (leN x d) (leN (times x y) (times c d))))))))
.

Definition CrownLaw : Prop :=
allN (fun x => allN (fun y => allN (fun c => allN (fun k => implies (leN (addN x y) (addN c c))
  (implies (leN two k) (implies (leN k three) (implies (ltN k c)
    (neN (addN (times x y) k) (times c c)))))))))
.

Definition HiddenLaw : Prop :=
allN (fun m => allN (fun d => allN (fun k => allN (fun x => allRows (fun t => implies (ltN zero m) (implies (eqN (high t) (Span d zero))
  (implies (leN two k) (implies (leN k three) (implies (ltN k d)
    (implies (has x (Sheet lit (times m two) t))
      (neN (addN x (times (times m two) k)) (Crown (times m two) d zero))))))))))))
.

Definition ShorterLaw : Prop :=
allN (fun m => allN (fun c => allN (fun b => allN (fun x => implies (leN three c)
 (implies (ltN b (Span c zero)) (implies (has x (Strip lit m b))
    (leN x (times m (times c (minus c one))))))))))
.

Theorem rectangle_law : RectangleLaw.
Proof.
  intros x y c d h p q. unfold leN,addN,times in *.
  assert (a:x*(x+y)<=x*(c+d)) by nia.
  assert (b:(c-x)*x<=(c-x)*d) by nia.
  rewrite !Nat.mul_sub_distr_r in b. nia.
Qed.

Lemma staircase x y c (h:x+y<2*c) : x*y<=c*(c-1).
Proof.
  destruct (Nat.le_decidable x (c-1)) as [p|p].
  - apply rectangle_law;unfold leN,addN;lia.
  - rewrite Nat.mul_comm. apply rectangle_law;unfold leN,addN;lia.
Qed.

Lemma lower_edge x y c (h:x+y<=c+c) (lo:x+2<=c) : x*y+4<=c*c.
Proof.
  assert (e:x*y<=(c-2)*(c+2)) by (apply rectangle_law;unfold leN,addN;lia).
  rewrite Nat.mul_sub_distr_r in e. nia.
Qed.

Theorem crown_law : CrownLaw.
Proof.
  intros x y c k h lo hi hc e. unfold leN,ltN,addN,times,two,three in *. unfold neN in e.
  destruct (Nat.lt_ge_cases (x+y) (2*c))as [sh|sh].
  - pose proof (staircase _ _ _ sh) as u. rewrite Nat.mul_sub_distr_l in u. nia.
  - destruct (Nat.le_gt_cases (x+2) c)as [b|b];[pose proof (lower_edge _ _ _ h b);lia|].
    destruct (Nat.le_gt_cases (y+2) c)as [g|g].
    + pose proof (lower_edge y x c ltac:(lia) g). nia.
    + assert (x=c /\ y=c \/ x=c-1 /\ y=c+1 \/ x=c+1 /\ y=c-1)by lia.
      destruct H as [[a b']|[[a b']|[a b']]];subst x y;try rewrite Nat.mul_sub_distr_l in e;
        try rewrite Nat.mul_sub_distr_r in e;nia.
Qed.

Theorem hidden_law : HiddenLaw.
Proof.
  intros m d k x t hm h lo hi hc mem e.
  unfold Sheet,useAll,has in mem. apply in_flat_map in mem.
  destruct mem as [a [ha hx]]. destruct (proj1 (value_law _ _ _) hx) as [i [ix v]].
  pose proof (upper _ _ ha).
  unfold eqN,ltN,leN,neN,Crown,Span,minus,addN,times,Weight,successor,two,one,three,zero in *.
  rewrite v,<- Nat.mul_add_distr_l,Nat.add_0_r in e.
  apply Nat.mul_cancel_l in e;[|lia].
  exact (crown_law (S i) (a-i) d k ltac:(unfold leN,addN;lia) lo hi hc e).
Qed.

Theorem shorter_law : ShorterLaw.
Proof.
  intros m c b x hc hb mem.
  destruct (proj1 (value_law _ _ _ ) mem) as [i [ok e]].
  unfold leN,ltN,Span,minus,addN,eqN,Weight,times,successor,three,one,zero in *.
  rewrite e. apply Nat.mul_le_mono_l,staircase. unfold minus. lia.
Qed.

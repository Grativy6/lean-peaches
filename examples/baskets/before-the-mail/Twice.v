From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom.

Definition Tallied : nat -> Row -> Prop :=
fun m r => both (RangeOK lit m r) (leN three (total r))
.

Definition Close : nat -> Row -> nat -> Row -> Prop :=
fun m r n t => both (Tallied m r) (both (Tallied n t)
    (Near one (Sheet lit m r) (Sheet lit n t)))
.

Definition RowsLaw : Prop :=
allN (fun n => allRows (fun t => allN (fun x => implies (has x (Sheet lit n t)) (divides n x))))
.

Definition TwoLaw : Prop :=
allN (fun m => allRows (fun r => allN (fun n => allRows (fun t => implies (Close m r n t) (divides n (times m two))))))
.

Definition RatioLaw : Prop :=
allN (fun m => allRows (fun r => allN (fun n => allRows (fun t => implies (Close m r n t) (implies (ltN m n) (eqN n (times m two)))))))
.

Definition CarryLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => allN (fun a => implies (Close m r (times m two) t)
  (implies (has a r) (both (Doubled a)
   (allN (fun x => implies (has x (Strip lit m a)) (has x (Sheet lit (times m two) t))))))))))
.

Theorem rows_law : RowsLaw.
Proof.
  intros n t x mem. unfold Sheet,useAll,has in mem.
  apply in_flat_map in mem. destruct mem as [a [_ h]].
  destruct (proj1 (value_law _ _ _) h) as [i [_ e]].
  exists (S i*(a-i)). rewrite Nat.mul_comm. exact e.
Qed.

Lemma first_pair m n a t (lo:2<=a) :
 Nat.divide n (m*2) \/ exists x, In x (Strip true m a) /\ ~In x (Sheet true n t).
Proof.
  destruct (in_dec Nat.eq_dec (m*a) (Sheet true n t)) as [f|f].
  - destruct (in_dec Nat.eq_dec (m*(2*(a-1))) (Sheet true n t)) as [g|g].
    + left. destruct (rows_law _ _ _ f) as [a1 e1].
      destruct (rows_law _ _ _ g) as [a2 e2].
      exists (2*a1-a2). rewrite Nat.mul_sub_distr_r. nia.
    + right. exists (m*(2*(a-1))). split;[|exact g].
      apply (proj2 (value_law _ _ _)). exists 1. split;[exact lo|reflexivity].
  - right. exists (m*a). split;[exact (foot_law true m a lo)|exact f].
Qed.

Theorem two_law : TwoLaw.
Proof.
  intros m r n t [[ok big] [_ near]]. change (3<=length r) in big.
  destruct r as [|a [|b r]];cbn [length] in big;try lia.
  destruct (first_pair m n a t (proj1 (proj2 ok a (in_eq _ _)))) as [d|[x [hx nx]]];[exact d|].
  destruct (first_pair m n b t (proj1 (proj2 ok b (or_intror (in_eq _ _))))) as [d|[y [hy ny]]];[exact d|].
  apply hit_yes in hx. apply hit_yes in hy.
  unfold lit in *. pose proof (hit_none _ _ nx) as xx. pose proof (hit_none _ _ ny) as yy.
  destruct (Nat.eq_dec x y) as [e|e].
  - subst y. pose proof (visit_law _ _ _ x near) as v.
    change (hits (Strip true m a++(Strip true m b++Sheet true m r)) x<=hits (Sheet true n t) x+1) in v.
    rewrite !hits_app in v. lia.
  - pose proof (Overlap.double_law _ _ _ _ _ e near) as d.
    pose proof (account true m a (a::b::r) (in_eq _ _) x).
    pose proof (account true m b (a::b::r) (or_intror (in_eq _ _)) y).
    unfold leN,addN,one in *. lia.
Qed.

Theorem ratio_law : RatioLaw.
Proof.
  intros m r n t h lt. destruct (two_law m r n t h) as [i e].
  assert (hm:0<m) by exact (proj1 (proj1 (proj1 h))).
  unfold ltN,times,two,eqN in *. destruct i as [|[|i]];nia.
Qed.

Theorem carry_law : CarryLaw.
Proof.
  intros m r t a h mem.
  assert (f:0<m) by exact (proj1 (proj1 (proj1 h))).
  pose proof (proj2 (proj1 (proj1 h)) a mem) as part.
  assert (lo:2<=a) by exact (proj1 part).
  assert (near:Near 1 (Sheet true m r) (Sheet true (m*2) t)) by exact (proj2 (proj2 h)).
  assert (x:0<hits (Strip true m a) (m*a)) by (apply hit_yes;exact (foot_law true m a lo)).
  assert (y:hits (Strip true m a) (m*a)<>1).
  { intro oneHit. destruct (proj1 (center_law _ _ _ _ f part) oneHit) as [_ [j [e g]]].
    change (a=S (j+j)) in e. change (m*a=m*(S j*S j)) in g.
    apply Nat.mul_cancel_l in g;nia. }
  assert (z:In (m*a) (Sheet true (m*2) t)).
  { apply (persist _ _ _ near). pose proof (account true m a r mem (m*a)). lia. }
  destruct (rows_law _ _ _ z) as [k uk].
  assert (eq:a=k+k).
  { apply Nat.mul_cancel_l with m;[lia|]. nia. }
  split;[exists k;exact eq|].
  intros v hv. apply hit_yes in hv.
  destruct (reflection_law _ _ _ v part) as [[j jh]|[_ [j [jh _]]]].
  - apply (persist _ _ _ near). pose proof (account true m a r mem v).
    unfold eqN,addN,lit in *. lia.
  - change (a=S (j+j)) in jh. lia.
Qed.

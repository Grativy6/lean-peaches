From Stdlib Require Import Arith Lia List.
Require Import RunNames Grants.
Import ListNotations.

Definition sameSize (x y : Row) := size x=size y.
Fixpoint mix (x y z : Row) : Prop :=
  match x,y,z with
  | [],[],[] => True
  | a::u,b::v,c::w => (c=a \/ c=b) /\ mix u v w
  | _,_,_ => False
  end.
Fixpoint high (x y : Row) : Row :=
  match x,y with a::u,b::v => Nat.max a b :: high u v | _,_ => [] end.
Fixpoint low (x y : Row) : Row :=
  match x,y with a::u,b::v => Nat.min a b :: low u v | _,_ => [] end.
Fixpoint gap (x y : Row) : nat :=
  match x,y with a::u,b::v => (a-b+(b-a))+gap u v | _,_ => 0 end.
Definition subN (x y : nat) := x-y.
Definition twice (n : nat) := n+n.
Definition row4 (a b c d : nat) : Row := [a;b;c;d].

Definition Safe : nat -> Row -> Row -> Prop :=
fun r x y => both (sameSize x y) (allRow (fun z => implies (mix x y z) (leN (total z) r)))
.

Definition Stage : nat -> Row -> Row -> Row -> Prop :=
fun r x y w => both (Safe r x w) (Safe r w y)
.

Definition PaidStage : nat -> Row -> Row -> Row -> Row -> Prop :=
fun r x y u w => both (below u w) (Stage r x y w)
.

Definition Shift : Row -> Row -> nat :=
fun x y => subN (total (high x y)) (total x)
.

Definition EdgeLaw : Prop :=
allRow (fun x => allRow (fun y => implies (sameSize x y)
  (both (mix x y (high x y)) (allRow (fun z => implies (mix x y z) (below z (high x y)))))))
.

Definition SafeLaw : Prop :=
allN (fun r => allRow (fun x => allRow (fun y =>
  iffP (Safe r x y) (both (sameSize x y) (leN (total (high x y)) r)))))
.

Definition DirectLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun x => allRow (fun y =>
  implies (Full k r x) (implies (Full k r y) (iffP (Safe r x y) (eqR x y)))))))
.

Definition StageLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun x => allRow (fun y =>
  implies (Full k r x) (implies (Full k r y)
    (allRow (fun w => iffP (Stage r x y w) (below w (low x y)))))))))
.

Definition SpendLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun x => allRow (fun y => allRow (fun u =>
  implies (Full k r x) (implies (Full k r y) (implies (below u x)
    (iffP (someRow (fun w => PaidStage r x y u w)) (below u y)))))))))
.

Definition RealizeLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun x => allRow (fun y =>
  implies (Full k r x) (implies (Full k r y) (Stage r x y (low x y)))))))
.

Definition PriceLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun x => allRow (fun y =>
  implies (Full k r x) (implies (Full k r y)
    (both (eqN (twice (Shift x y)) (gap x y))
     (both (eqN (addN (total (low x y)) (Shift x y)) r)
       (eqN (total (high x y)) (addN r (Shift x y))))))))))
.

Definition OptimalLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun x => allRow (fun y =>
  implies (Full k r x) (implies (Full k r y) (allRow (fun w =>
    implies (Stage r x y w)
      (both (leN (addN (total w) (Shift x y)) r)
        (iffP (eqN (addN (total w) (Shift x y)) r) (eqR w (low x y)))))))))))
.

Definition Old : Row :=
row4 zero one seven one
.

Definition New : Row :=
row4 one one six one
.

Definition DeskLaw : Prop :=
both (both (Full three nine Old) (Full three nine New))
  (both (eqN (Shift Old New) one)
    (both (eqN (total (high Old New)) (addN nine one))
      (both (eqN (total (low Old New)) eight)
        (deny (someRow (fun w => PaidStage nine Old New Old w))))))
.

Lemma identical x : below x x.
Proof. apply reflexive. Qed.

Lemma transitive x y z (e : below x y) (f : below y z) : below x z.
Proof.
  revert y z e f. induction x as [|a x ih];intros [|b y] [|c z] e f;
    try contradiction;try constructor.
  - exact (Nat.le_trans _ _ _ (proj1 e) (proj1 f)).
  - exact (ih y z (proj2 e) (proj2 f)).
Qed.

Lemma increase x y (h : below x y) :
    sameSize x y /\ total x<=total y /\ (total y<=total x -> x=y).
Proof.
  split.
  - revert y h. induction x as [|a x ih];intros [|b y] h;try contradiction;try reflexivity.
    exact (f_equal S (ih y (proj2 h))).
  - exact (conj (monotone _ _ h) (rigid _ _ h)).
Qed.

Lemma components x y (s : sameSize x y) :
    below x (high x y) /\ below y (high x y) /\ below (low x y) x /\ below (low x y) y.
Proof.
  revert y s. induction x as [|a x ih]; intros [|b y] s;try discriminate.
  - repeat split.
  - destruct (ih y (Nat.succ_inj _ _ s)) as [l [h [c d]]].
    cbn [below high low]. repeat split;auto;lia.
Qed.

Lemma lower x y w (a : below w x) (b : below w y) : below w (low x y).
Proof.
  revert x y a b. induction w as [|c w ih];intros [|u x] [|v y] a b;try contradiction.
  - constructor.
  - split.
    + apply Nat.min_glb;[exact (proj1 a)|exact (proj1 b)].
    + exact (ih x y (proj2 a) (proj2 b)).
Qed.

Lemma high_left x y (a : below y x) : high x y=x /\ high y x=x.
Proof.
  revert y a. induction x as [|u x ih];intros [|v y] a;try contradiction.
  - split;reflexivity.
  - destruct a as [l e]. destruct (ih y e) as [h k]. cbn [high].
    rewrite h,k,(Nat.max_l u v l),(Nat.max_r v u l). auto.
Qed.

Theorem edge_law : EdgeLaw.
Proof.
  intros x y s. revert y s. induction x as [|a x ih];intros [|b y] s;try discriminate.
  - split;[constructor|]. intros [|c z] h;[constructor|contradiction].
  - destruct (ih y (Nat.succ_inj _ _ s)) as [m v]. split.
    + split;[lia|exact m].
    + intros [|c z] h;[contradiction|]. destruct h as [p q].
      split;[lia|exact (v z q)].
Qed.

Theorem safe_law : SafeLaw.
Proof.
  intros r x y. split.
  - intros [s h]. exact (conj s (h _ (proj1 (edge_law x y s)))).
  - intros [s h]. split;[exact s|]. intros z m.
    exact (Nat.le_trans _ _ _ (monotone _ _ (proj2 (edge_law x y s) z m)) h).
Qed.

Lemma same k r x y (a : Full k r x) (b : Full k r y) : sameSize x y.
Proof. exact (eq_trans (proj1 a) (eq_sym (proj1 b))). Qed.

Lemma left_full k r x (a : Full k r x) w : Safe r x w <-> below w x.
Proof.
  pose proof (safe_law r x w) as h. unfold iffP in h. rewrite h.
  split.
  - intros [s b]. destruct (components _ _ s) as [u [v _]].
    assert (e : x=high x w) by (apply rigid;[exact u|now rewrite (proj2 a)]).
    rewrite e. exact v.
  - intro v. split.
    + exact (eq_sym (proj1 (increase _ _ v))).
    + rewrite (proj1 (high_left _ _ v)),(proj2 a). reflexivity.
Qed.

Lemma right_full k r y (a : Full k r y) w : Safe r w y <-> below w y.
Proof.
  pose proof (safe_law r w y) as h. unfold iffP in h. rewrite h.
  split.
  - intros [s b]. destruct (components _ _ s) as [u [v _]].
    assert (e : y=high w y) by (apply rigid;[exact v|now rewrite (proj2 a)]).
    rewrite e. exact u.
  - intro v. split.
    + exact (proj1 (increase _ _ v)).
    + rewrite (proj2 (high_left _ _ v)),(proj2 a). reflexivity.
Qed.

Theorem direct_law : DirectLaw.
Proof.
  intros k r x y a b. unfold iffP. rewrite (left_full _ _ _ a y).
  split.
  - intro h. symmetry. apply rigid;[exact h|]. rewrite (proj2 a),(proj2 b). reflexivity.
  - intro e. unfold eqR in e. subst. apply identical.
Qed.

Theorem stage_law : StageLaw.
Proof.
  intros k r x y a b w. destruct (components _ _ (same _ _ _ _ a b)) as [_ [_ [u v]]].
  unfold Stage,both,iffP. rewrite (left_full _ _ _ a w),(right_full _ _ _ b w).
  split.
  - intros [l t]. exact (lower x y w l t).
  - intro h. exact (conj (transitive _ _ _ h u) (transitive _ _ _ h v)).
Qed.

Theorem spend_law : SpendLaw.
Proof.
  intros k r x y u a b d. split.
  - intros [w [e [_ next]]]. exact (transitive _ _ _ e (proj1 (right_full _ _ _ b w) next)).
  - intro v. exists u. exact (conj (identical _) (conj (proj2 (left_full _ _ _ a u) d)
      (proj2 (right_full _ _ _ b u) v))).
Qed.

Theorem realize_law : RealizeLaw.
Proof.
  intros k r x y a b. exact (proj2 (stage_law k r x y a b _) (identical _)).
Qed.

Lemma totals x y (s : sameSize x y) :
    total (high x y)+total (low x y)=total x+total y /\
    total (low x y)+gap x y=total (high x y).
Proof.
  revert y s. induction x as [|a x ih];intros [|b y] s;try discriminate.
  - split;reflexivity.
  - pose proof (ih y (Nat.succ_inj _ _ s)). cbn [high low gap total]. lia.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros k r x y a b. destruct (totals _ _ (same _ _ _ _ a b)) as [p q].
  destruct a as [_ l]. destruct b as [_ t]. unfold eqN in l,t.
  unfold both,eqN,addN,twice,Shift,subN. lia.
Qed.

Theorem optimal_law : OptimalLaw.
Proof.
  intros k r x y a b w h. destruct (increase _ _ (proj1 (stage_law _ _ _ _ a b w) h)) as [_ [l e]].
  pose proof (proj1 (proj2 (price_law _ _ _ _ a b))) as amount. unfold eqN,addN in amount.
  unfold both,iffP,leN,eqN,eqR,addN. split;[lia|]. split.
  - intro hit. apply e. lia.
  - now intros ->.
Qed.

Theorem desk_law : DeskLaw.
Proof.
  assert (a : Full three nine Old) by (split;reflexivity).
  assert (b : Full three nine New) by (split;reflexivity).
  split; [exact (conj a b)|].
  split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  intro h. pose proof (proj1 (spend_law three nine Old New Old a b (identical _)) h) as l.
  pose proof (proj1 (proj2 (proj2 l))) as bad. change (7<=6) in bad. lia.
Qed.

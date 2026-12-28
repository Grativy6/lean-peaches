From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak.

Definition Near : nat -> Row -> Row -> Prop :=
fun k u v => someRow (fun p => someRow (fun q =>
  both (leN (total p) k) (both (leN (total q) k)
    (sameBag (unite u p) (unite v q)))))
.

Definition Trip : nat -> Row -> Row -> Row -> Row -> Prop :=
fun k u v w t => someN (fun a => someN (fun b =>
  both (leN (addN a b) k) (both (Near a u w) (Near b v t))))
.

Definition SameLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => implies (sameBag u v) (Near k u v))))
.

Definition ReverseLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => implies (Near k u v) (Near k v u))))
.

Definition EqualLaw : Prop :=
allRows (fun u => allRows (fun v => iffP (Near zero u v) (sameBag u v)))
.

Definition HigherLaw : Prop :=
allN (fun k => allN (fun d => allRows (fun u => allRows (fun v => implies (leN k d) (implies (Near k u v) (Near d u v))))))
.

Definition ComposeLaw : Prop :=
allN (fun k => allN (fun d => allRows (fun u => allRows (fun v => allRows (fun w => implies (Near k u v) (implies (Near d v w) (Near (addN k d) u w)))))))
.

Definition VisitLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => allN (fun x => implies (Near k u v) (leN (hits u x) (addN (hits v x) k))))))
.

Definition DoubleLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => allN (fun x => allN (fun y => implies (neN x y) (implies (Near k u v)
  (leN (addN (hits u x) (hits u y)) (addN (addN (hits v x) (hits v y)) k))))))))
.

Definition DropLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => allRows (fun r => allRows (fun s => allRows (fun t => implies (sameBag u (unite r s)) (implies (sameBag v (unite r t))
  (implies (Near k u v) (Near k s t)))))))))
.

Definition BackLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Trip k u v w t) (Trip k w t u v))))))
.

Definition RoundLaw : Prop :=
allN (fun k => allN (fun d => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => allRows (fun r => allRows (fun s => implies (Trip k u v w t) (implies (Trip d w t r s)
  (Trip (addN k d) u v r s))))))))))
.

Theorem same_law : SameLaw.
Proof. intros k u v h. exists [],[]. split;[apply Nat.le_0_l|].
 split;[apply Nat.le_0_l|]. now apply Permutation_app_tail. Qed.

Theorem reverse_law : ReverseLaw.
Proof. intros k u v [p [q [l [r h]]]]. exists q,p. repeat split;try assumption.
 now apply Permutation_sym. Qed.

Theorem equal_law : EqualLaw.
Proof. intros u v. split;[|apply same_law].
 intros [p [q [l [r h]]]]. change (length p<=0) in l. change (length q<=0) in r.
 destruct p,q;cbn in l,r;try lia. unfold unite in h. now rewrite !app_nil_r in h. Qed.

Theorem higher_law : HigherLaw.
Proof. intros k d u v hd [p [q [l [r h]]]]. exists p,q. repeat split;try assumption;
  unfold leN in *;lia. Qed.

Lemma offset (p q r s : Row) (e:sameBag (unite p r) (unite q s)) x :
  hits p x + hits r x = hits q x + hits s x.
Proof. unfold hits. rewrite <- !count_occ_app. now apply (proj1 (Permutation_count_occ Nat.eq_dec _ _)). Qed.

Theorem compose_law : ComposeLaw.
Proof. intros k d u v w [p [q [l [r h]]]] [a [b [f [g e]]]].
  exists (p++a),(q++b). unfold leN,total,addN in *. rewrite !length_app.
  split;[lia|]. split;[lia|]. apply (proj2 (Permutation_count_occ Nat.eq_dec _ _)).
  intro x. pose proof (offset _ _ _ _ h x) as m. pose proof (offset _ _ _ _ e x) as n.
  unfold hits in *. unfold unite. rewrite !count_occ_app. lia.
Qed.

Theorem visit_law : VisitLaw.
Proof. intros k u v x [p [q [_ [r h]]]]. pose proof (offset _ _ _ _ h x) as m.
  pose proof (count_occ_bound Nat.eq_dec x q). unfold leN,addN,total,hits in *. lia. Qed.

Lemma two_count (s:Row) (x y:nat) (ne:x<>y) : hits s x + hits s y <= length s.
Proof. unfold hits. induction s as [|a t H];simpl;[lia|].
 destruct (Nat.eq_dec a x),(Nat.eq_dec a y);lia. Qed.

Theorem double_law : DoubleLaw.
Proof. intros k u v x y ne [p [q [_ [r h]]]].
  pose proof (offset _ _ _ _ h x). pose proof (offset _ _ _ _ h y).
  pose proof (two_count q x y ne). unfold leN,addN,total in *. lia. Qed.

Theorem drop_law : DropLaw.
Proof. intros k u v r s t g f [p [q [l [b h]]]]. exists p,q.
  split;[exact l|]. split;[exact b|]. apply (proj2 (Permutation_count_occ Nat.eq_dec _ _)).
  intro x. pose proof (offset _ _ _ _ h x) as m. unfold hits in m.
  unfold sameBag,unite in g,f. rewrite (proj1 (Permutation_count_occ Nat.eq_dec _ _) g x),
    (proj1 (Permutation_count_occ Nat.eq_dec _ _) f x) in m.
  unfold unite. rewrite !count_occ_app in m. rewrite !count_occ_app. lia. Qed.

Theorem back_law : BackLaw.
Proof. intros k u v w t [a [b [h [f g]]]]. exists a,b. split;[exact h|].
  split;now apply reverse_law. Qed.

Theorem round_law : RoundLaw.
Proof. intros k d u v w t r s [a [b [h [f g]]]] [c [e [j [l m]]]].
  exists (a+c),(b+e). split;[unfold addN,leN in *;lia|]. split;
  eapply compose_law;eassumption. Qed.

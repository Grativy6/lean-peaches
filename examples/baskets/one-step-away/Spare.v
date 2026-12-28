From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier.
Import ListNotations.

Definition twelve := 12.
Definition sixteen := 16.
Definition budget := 192.
Definition top7 := bits7 true true true true true true true.
Definition price s :=
  match count 7 s with 0 | 1 => 0 | 2 | 3 => 2 | 4 | 5 => 1 | _ => 3 end.
Definition cost x := mass 7 (fun s => price s * ball 7 1 x s).

Definition WeightLaw : Prop :=
both (eqN (mass seven price) budget)
  (allSeen (fun x => leN (cost x) (times twelve (successor (ball seven zero x top7)))))
.

Definition DistinctLaw : Prop :=
allN (fun d => allN (fun m => iffP (FreshPlan d m)
  (both (leN d seven) (leN (addN fifteen (times sixteen d)) m))))
.

Definition OneLossLaw : Prop :=
allN (fun m => both (iffP (CopyPlan one m) (leN (times two fifteen) m))
  (iffP (FreshPlan one m) (leN (addN fifteen sixteen) m)))
.

Definition LastLaw : Prop :=
both (FreshPlan seven (addN fifteen (times sixteen seven)))
 (allN (fun m => implies (FreshPlan (successor seven) m) (eqN zero one)))
.

Definition testAll (f : Rule) := mass 7 (fun x => if f x =? 0 then 1 else 2).
Lemma fromTest f (stable : stableOn 7 f) (ok : testAll f = 128) s : f s=0.
Proof.
  pose proof (every_one 7 (fun x => if f x =? 0 then 1 else 2)
    ltac:(intros x y h;now rewrite (stable x y h))
    ltac:(intro x;cbv beta;destruct (f x =? 0);lia) ok s)as e. cbv beta in e.
  destruct (f s =? 0)eqn:q. now apply Nat.eqb_eq. discriminate.
Qed.
Lemma stable_ball k s x y (h : forall i, i<7 -> x i=y i) :
  ball 7 k x s=ball 7 k y s.
Proof.
  pose proof (stable_score 7 k [s] x y h) as a. cbn [score]in a.
  rewrite !Nat.add_0_r in a. unfold ball,Dist,addN in *.
  now rewrite (Nat.add_comm (gap 7 x s)),(Nat.add_comm (gap 7 y s)).
Qed.

Definition extra x := cost x - 12 * S(ball 7 0 x top7).
Theorem weight_law : WeightLaw.
Proof.
  split. vm_compute. reflexivity.
  assert (stable : stableOn 7 extra).
  { intros x y h. assert (a : cost x=cost y).
    { apply mass_ext. intro s. now rewrite (stable_ball 1 s x y h). }
    unfold extra. now rewrite a,(stable_ball 0 top7 x y h). }
  assert (ok : testAll extra = 128) by (vm_compute;reflexivity).
  intro x. apply Nat.sub_0_le. exact (fromTest _ stable ok x).
Qed.

Definition layer i : Frame := map (fun x => flip x i) (empty::tray).
Fixpoint spare d : Frame :=
  match d with 0 => tray | S i => layer i ++ spare i end.

Lemma all_distinct : Fresh (spare 7).
Proof.
  assert (stable : stableOn 7 (fun x => score 7 0 (spare 7) x - 1)).
  { intros x y eq. now rewrite (stable_score 7 0 (spare 7) x y eq). }
  assert (ok : testAll (fun x => score 7 0 (spare 7) x - 1)=128) by (vm_compute;reflexivity).
  intro x. apply Nat.sub_0_le. exact (fromTest _ stable ok x).
Qed.

Lemma price_zero s (h : Dist 7 empty s <= 1) : price s=0.
Proof.
  assert (t : forall n, Dist n empty s=count n s).
  { intro n. unfold Dist,addN,gap,empty. induction n. reflexivity.
    cbn [count andb negb] in *. rewrite andb_true_r. lia. }
  rewrite t in h. unfold price. destruct (count 7 s) as [|[|j]];try reflexivity;lia.
Qed.

Lemma charge r : mass 7 (fun s => price s * score 7 1 r s) <=
    12 * (length r + score 7 0 r top7).
Proof.
  induction r as [|x r ih].
  - transitivity (mass 7 (fun _=>0)). apply mass_ge. intro s. cbn [score]. lia.
    rewrite constant_mass. lia.
  - assert (unit : mass 7 (fun s => price s * ball 7 1 x s) <= 12*S(ball 7 0 x top7))
      by exact (proj2 weight_law x).
    transitivity (mass 7 (fun s => price s * ball 7 1 x s + price s * score 7 1 r s)).
    + apply mass_ge. intro s. cbn [score]. rewrite Nat.mul_add_distr_l. lia.
    + rewrite mass_add. cbn [length score]. lia.
Qed.

Lemma fresh_bound r d (single : Fresh r) (h : Margin d r) :
    d<=7 /\ 15+16*d <= length r.
Proof.
  assert (lo : mass 7 (fun s => S d * price s) <= mass 7 (fun s => price s * score 7 1 r s)).
  { apply mass_ge. intro s. destruct (le_dec (Dist 7 empty s) 1)as [e|e].
    - rewrite (price_zero s e). lia.
    - rewrite Nat.mul_comm. apply Nat.mul_le_mono_l. apply (h s). change (2<=Dist 7 empty s). lia. }
  assert (amount : mass 7 price = 192) by exact (proj1 weight_law).
  rewrite mass_scale,amount in lo. pose proof (charge r) as hi.
  assert (cap : score 7 0 r top7<=1) by exact (single top7).
  pose proof (mass_ge 7 (score 7 0 r) (fun _=>1) single) as bound.
  rewrite score_mass,constant_mass in bound. change (length r*1<=128*1)in bound. lia.
Qed.

Lemma shift_eq n x y i : Dist n (flip x i) y = Dist n x (flip y i).
Proof.
  induction n as [|k ih]. reflexivity.
  rewrite !dist_step,ih. unfold flip.
  destruct (Nat.eq_dec k i);destruct (x k),(y k);reflexivity.
Qed.
Lemma layer_one i s : score 7 1 (layer i) s=1.
Proof.
  assert (mapped : forall r : Frame,
      score 7 1 (map (fun x => flip x i) r) s = score 7 1 r (flip s i)).
  { intro r. induction r as [|x r ih]. reflexivity.
    cbn [map score]. rewrite ih. unfold ball. now rewrite shift_eq. }
  unfold layer. rewrite mapped. exact (proj2 inventory_law (flip s i)).
Qed.
Lemma smaller i j (e : i<=j) s : score 7 0 (spare i) s <= score 7 0 (spare j) s.
Proof.
  induction e as [|j h ih]. lia.
  change (score 7 0 (spare i) s <= score 7 0 (layer j ++ spare j) s).
  rewrite sum_rows. lia.
Qed.
Lemma spare_upper d : length (spare d)=15+16*d /\ Margin d (spare d).
Proof.
  induction d as [|d [a b]].
  - split. reflexivity. intros s far. exact (Nat.eq_le_incl _ _ (eq_sym (tray_far s far))).
  - split.
    + change (length (layer d ++ spare d) = 15+16*S d). rewrite length_app,a.
      change (16+(15+16*d)=15+16*S d). lia.
    + intros s far. change (S(S d) <= score 7 1 (layer d ++ spare d) s).
      specialize (b s far). change (S d <= score 7 1 (spare d) s)in b.
      rewrite sum_rows,layer_one. lia.
Qed.

Theorem distinct_law : DistinctLaw.
Proof.
  intros d m. split.
  - intros [r [l [f h]]]. destruct (fresh_bound r d f (proj1 (loss_law d r) h))as [u v].
    split. exact u. exact (Nat.le_trans _ _ _ v l).
  - intros [limit rows]. exists (spare d). split.
    + change (length (spare d)<=m). rewrite (proj1 (spare_upper d)). exact rows.
    + split. intro s. exact (Nat.le_trans _ _ _ (smaller d 7 limit s) (all_distinct s)).
      exact (proj2 (loss_law _ _) (proj2 (spare_upper d))).
Qed.
Theorem one_loss_law : OneLossLaw.
Proof.
  intro m. split. exact (copy_law 1 m).
  split. intro h. exact (proj2 (proj1 (distinct_law 1 m) h)).
  intro h. apply (proj2 (distinct_law 1 m)). split. change (1<=7). lia. exact h.
Qed.
Theorem last_law : LastLaw.
Proof.
  split. apply (proj2 (distinct_law _ _)). split;apply Nat.le_refl.
  intros m h. pose proof (proj1 (proj1 (distinct_law 8 m) h))as e.
  change (8<=7)in e. lia.
Qed.

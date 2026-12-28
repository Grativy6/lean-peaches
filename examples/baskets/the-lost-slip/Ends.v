From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap.

Definition Rim : nat -> nat -> Row -> Prop :=
fun m x u => both (leN two (hits u x))
  (both (leN two (hits u (minus m x)))
    (allN (fun z => implies (has z u)
      (both (leN x z) (leN z (minus m x))))))
.

Definition RepeatLaw : Prop :=
allN (fun m => allN (fun a => implies (SoundPart off m a)
 (both (leN two (hits (Strip off m a) (ratio m a)))
       (leN two (hits (Strip off m a) (minus m (ratio m a)))))))
.

Definition EndsLaw : Prop :=
allN (fun m => allRows (fun r => implies (RangeOK off m r) (implies (has (high r) r)
 (Rim m (ratio m (high r)) (Sheet off m r)))))
.

Definition NearScaleLaw : Prop :=
allRows (fun r => allRows (fun t => implies (RangeOK off (timesAll r) r)
 (implies (RangeOK off (timesAll t) t)
   (implies (Near one (Sheet off (timesAll r) r) (Sheet off (timesAll t) t))
     (eqN (timesAll r) (timesAll t))))))
.

Lemma account q m a s (h:In a s) x : hits (Strip q m a) x <= hits (Sheet q m s) x.
Proof.
  destruct (in_split _ _ h) as [p [u e]]. subst s.
  unfold Sheet,useAll. rewrite flat_map_app. cbn [flat_map]. rewrite !hits_app. lia.
Qed.

Lemma first_two (x y:nat) (u:Row) : 2<=hits ([x;y]++u++[y;x]) x /\ 2<=hits ([x;y]++u++[y;x]) y.
Proof.
  rewrite !hits_app. unfold hits. cbn [count_occ].
  destruct (Nat.eq_dec x x),(Nat.eq_dec y y),(Nat.eq_dec x y),(Nat.eq_dec y x);lia.
Qed.

Theorem repeat_law : RepeatLaw.
Proof.
  intros m a h.
  assert (lo:2<=a) by exact (proj1 h).
  set (q:=m/a).
  assert (scale:a*q=m) by exact (proj2 h eq_refl).
  change (2 <= hits (Strip false m a) q /\ 2 <= hits (Strip false m a) (m-q)).
  assert (start:AtIndex false m a 0=[q;m-q]).
  { change ([1*q;m-1*q]=[q;m-q]). now rewrite Nat.mul_1_l. }
  destruct (Nat.eq_dec a 2) as [e|e].
  - assert (r:Strip false m a=[q;q]).
    { change (flat_map (AtIndex false m a) (seq 0 (a-1))=[q;q]).
      replace (a-1) with 1 by lia. cbn [seq flat_map]. rewrite start.
      replace (m-q) with q by nia. reflexivity. }
    rewrite r. replace (m-q) with q by nia.
    unfold hits. cbn [count_occ]. destruct (Nat.eq_dec q q);lia.
  - assert (last:AtIndex false m a (a-2)=[m-q;q]).
    { change ([S (a-2)*q;m-S (a-2)*q]=[m-q;q]). f_equal;[nia|]. f_equal;nia. }
    change (2<=hits (flat_map (AtIndex false m a) (seq 0 (a-1))) q /\
            2<=hits (flat_map (AtIndex false m a) (seq 0 (a-1))) (m-q)).
    replace (a-1) with (S (a-2)) by lia. rewrite seq_S,flat_map_app.
    assert (eq:flat_map (AtIndex false m a) (seq 0 (a-2)) =
       [q;m-q] ++ flat_map (AtIndex false m a) (seq 1 (a-3))).
    { replace (a-2) with (S (a-3)) by lia. cbn [seq flat_map]. now rewrite start. }
    rewrite eq. cbn [flat_map Nat.add]. rewrite last,app_nil_r. rewrite <- app_assoc.
    apply first_two.
Qed.

Theorem ends_law : EndsLaw.
Proof.
  intros m r h hr. pose proof (proj2 h _ hr) as a.
  destruct (repeat_law m _ a) as [l g].
  split;[exact (Nat.le_trans _ _ _ l (account false m _ r hr _))|].
  split;[exact (Nat.le_trans _ _ _ g (account false m _ r hr _))|].
  intros z hz. change (In z (flat_map (Strip false m) r)) in hz.
  apply in_flat_map in hz. destruct hz as [b [hb mem]].
  pose proof (proj2 h _ hb) as u.
  pose proof (upper _ _ hb) as ub.
  assert (p:m/b <= z) by exact (least_law false m b z u mem).
  destruct (pair_law m b z u mem) as [zm rest].
  assert (q:m/b<=m-z) by exact (least_law false m b _ u rest).
  assert (q1:b*(m/b)=m) by exact (proj2 u eq_refl).
  assert (q2:high r*(m/high r)=m) by exact (proj2 a eq_refl).
  assert (q3:2<=b) by exact (proj1 u).
  change (m/high r<=z /\ z<=m-m/high r). unfold leN in zm. nia.
Qed.

Lemma persist s t z (b:Near 1 s t) (p:2<=hits s z) : In z t.
Proof. pose proof (visit_law _ _ _ z b). apply hit_yes. unfold leN,addN in *. lia. Qed.

Lemma survives m n x y u v (a:Rim m x u) (b:Rim n y v)
 (d:Near 1 u v) : y<=x /\ m-x<=n-y.
Proof. split.
  - exact (proj1 (proj2 (proj2 b) _ (persist _ _ _ d (proj1 a)))).
  - exact (proj2 (proj2 (proj2 b) _ (persist _ _ _ d (proj1 (proj2 a))))).
Qed.

Theorem near_scale_law : NearScaleLaw.
Proof.
  intros r t h f d.
  destruct (Nat.eq_dec (length r) 0) as [r0|r0];destruct (Nat.eq_dec (length t) 0) as [t0|t0].
  - destruct r,t;cbn in r0,t0;try lia. reflexivity.
  - pose proof (ends_law _ _ f (high_in t ltac:(lia))) as b.
    pose proof (persist _ _ _ (reverse_law _ _ _ d) (proj1 b)).
    destruct r;[contradiction|cbn in r0;lia].
  - pose proof (ends_law _ _ h (high_in r ltac:(lia))) as a.
    pose proof (persist _ _ _ d (proj1 a)).
    destruct t;[contradiction|cbn in t0;lia].
  - pose proof (high_in r ltac:(lia)) as hr.
    pose proof (high_in t ltac:(lia)) as ht.
    pose proof (ends_law _ _ h hr) as a. pose proof (ends_law _ _ f ht) as b.
    pose proof (survives _ _ _ _ _ _ a b d) as u.
    pose proof (survives _ _ _ _ _ _ b a (reverse_law _ _ _ d)) as v.
    assert (mr:high r*(timesAll r/high r)=timesAll r) by exact (proj2 (proj2 h _ hr) eq_refl).
    assert (mt:high t*(timesAll t/high t)=timesAll t) by exact (proj2 (proj2 f _ ht) eq_refl).
    assert (pr:2<=high r) by exact (proj1 (proj2 h _ hr)).
    assert (pt:2<=high t) by exact (proj1 (proj2 f _ ht)).
    unfold eqN,ratio in *. nia.
Qed.

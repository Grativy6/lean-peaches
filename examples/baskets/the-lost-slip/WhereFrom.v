From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels.

Definition Centered : bool -> nat -> nat -> nat -> Prop :=
fun q m a x => both (eqB q lit) (someN (fun j =>
  both (eqN a (successor (addN j j))) (eqN x (times m (times (successor j) (successor j))))))
.

Definition Doubled : nat -> Prop :=
fun v => someN (fun k => eqN v (addN k k))
.

Definition Alone : bool -> nat -> Row -> nat -> Prop :=
fun q m r x => someN (fun a => someRow (fun s =>
  both (sameBag r (push a s)) (both (Centered q m a x) (eqN (hits (Sheet q m s) x) zero))))
.

Definition ReflectionLaw : Prop :=
allB (fun q => allN (fun m => allN (fun a => allN (fun x => implies (SoundPart q m a)
  (either (Doubled (hits (Strip q m a) x)) (Centered q m a x))))))
.

Definition PairPriceLaw : Prop :=
allN (fun m => allRows (fun r => allN (fun x => implies (RangeOK off m r) (Doubled (hits (Sheet off m r) x)))))
.

Definition CenterLaw : Prop :=
allB (fun q => allN (fun m => allN (fun a => allN (fun x => implies (ltN zero m) (implies (SoundPart q m a)
  (iffP (eqN (hits (Strip q m a) x) one) (Centered q m a x)))))))
.

Definition AloneLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allN (fun x => implies (RangeOK q m r)
  (iffP (eqN (hits (Sheet q m r) x) one) (Alone q m r x))))))
.

Definition CaseLaw : Prop :=
both (eqN (hits (Sheet off (timesAll (push two (push four blank)))
    (push two (push four blank))) four) four)
  (eqN (hits (Sheet lit one (push two (push two (push three blank)))) four) one)
.

Lemma turn (q:bool) m a i j x (h:SoundPart q m a)
 (e:i+j+1=if q then a else a-1) :
 hits (AtIndex q m a i) x=hits (AtIndex q m a j) x.
Proof.
  destruct q.
  - change (hits [m*(S i*(a-i))] x=hits [m*(S j*(a-j))] x).
    replace (a-i) with (S j) by lia. replace (a-j) with (S i) by lia.
    now rewrite (Nat.mul_comm (S i) (S j)).
  - assert (f:a*(m/a)=m) by exact (proj2 h eq_refl).
    assert (sum:S i*(m/a)+S j*(m/a)=m).
    { rewrite <- Nat.mul_add_distr_r. replace (S i+S j) with a by lia. exact f. }
    change (hits [S i*(m/a);m-S i*(m/a)] x=hits [S j*(m/a);m-S j*(m/a)] x).
    replace (m-S i*(m/a)) with (S j*(m/a)) by lia.
    replace (m-S j*(m/a)) with (S i*(m/a)) by lia.
    unfold hits. apply (proj1 (Permutation_count_occ Nat.eq_dec _ _)),perm_swap.
Qed.

Lemma block_pairs q m a x (h:SoundPart q m a) n : forall i,
 i+i+n=(if q then a else a-1) ->
 Doubled (hits (flat_map (AtIndex q m a) (seq i n)) x) \/ Centered q m a x.
Proof.
 induction n as [n ih] using lt_wf_ind. intros i e.
 destruct n as [|[|n]].
 - left. exists 0. reflexivity.
 - change (Doubled (hits (AtIndex q m a i++[]) x) \/ Centered q m a x).
   rewrite app_nil_r. destruct q.
   + change (Doubled (hits [m*(S i*(a-i))] x) \/ Centered true m a x).
     replace (a-i) with (S i) by lia.
     destruct (Nat.eq_dec x (m*(S i*S i)))as [v|v].
     * right. split;[reflexivity|]. exists i. split;[change (a=S (i+i));lia|exact v].
     * left. exists 0. apply hit_none. simpl. intuition.
   + assert (p:a*(m/a)=m) by exact (proj2 h eq_refl).
     assert (s:S i*(m/a)+S i*(m/a)=m).
     { rewrite <- Nat.mul_add_distr_r. replace (S i+S i) with a by lia. exact p. }
     left. change (Doubled (hits [S i*(m/a);m-S i*(m/a)] x)).
     replace (m-S i*(m/a)) with (S i*(m/a)) by lia.
     exists (hits [S i*(m/a)] x). exact (hits_app [S i*(m/a)] [S i*(m/a)] x).
 - destruct (ih n ltac:(lia) (S i) ltac:(lia)) as [[k f]|c];[|right;exact c].
   left. exists (hits (AtIndex q m a i) x+k). unfold eqN,addN in *.
   rewrite seq_S. rewrite flat_map_app. cbn [seq flat_map]. rewrite app_nil_r,!hits_app.
   pose proof (turn q m a i (i+S n) x h ltac:(lia)). lia.
Qed.

Theorem reflection_law : ReflectionLaw.
Proof. intros q m a x h. apply block_pairs;[exact h|]. destruct q;reflexivity. Qed.

Theorem pair_price_law : PairPriceLaw.
Proof.
 intros m r x ok. induction r as [|a t ih];[exists 0;reflexivity|].
 destruct (ih (conj (proj1 ok) (fun b hb=>proj2 ok b (or_intror hb)))) as [k e].
 destruct (reflection_law off m a x (proj2 ok _ (in_eq _ _))) as [[n f]|z].
 - exists (n+k). unfold eqN,addN in *. change (hits (Strip off m a++Sheet off m t) x=n+k+(n+k)).
   rewrite hits_app. lia.
 - destruct z as [ff _]. discriminate.
Qed.

Theorem center_law : CenterLaw.
Proof.
 intros q m a x hm h. split.
 - intro e. destruct (reflection_law _ _ _ x h) as [[n f]|p];[|exact p].
   unfold eqN,addN,one in *. lia.
 - intros [p [i [e v]]]. change (q=true) in p.
   change (a=S (i+i)) in e. change (x=m*(S i*S i)) in v.
   assert (l:2<=a) by exact (proj1 h). subst q x.
   assert (s:a=Span (S i) 0) by (unfold Span,minus,addN,one;lia).
   rewrite s. pose proof (proj1 (proj2 (block_law m (S i) 0 hm ltac:(change (2<=S i);lia) (Nat.le_0_l _)))) as g.
   unfold Crown,addN,times in g. rewrite Nat.add_0_r in g. exact g.
Qed.

Theorem alone_law : AloneLaw.
Proof.
 intros q m r x ok. split.
 - intro occ. change (hits (Sheet q m r) x=1) in occ.
   assert (s:In x (Sheet q m r)) by (apply hit_yes;lia).
   unfold Sheet,useAll in s. apply in_flat_map in s. destruct s as [a [mem hv]].
   pose proof (cut_step _ _ mem) as f.
   pose proof (sheet_perm q m _ _ f) as e.
   change (sameBag (Sheet q m r) (Strip q m a++Sheet q m (eraseOne a r))) in e.
   assert (cnt:hits (Sheet q m r) x=hits (Strip q m a++Sheet q m (eraseOne a r)) x)
     by (apply (proj1 (Permutation_count_occ Nat.eq_dec _ _));exact e).
   rewrite hits_app in cnt. apply hit_yes in hv.
   exists a,(eraseOne a r). split;[exact f|]. split.
   + apply (proj1 (center_law q m a x (proj1 ok) (proj2 ok _ mem))). unfold eqN,one. lia.
   + unfold eqN,zero. lia.
 - intros [a [s [f [p none]]]].
   pose proof (Permutation_in a (Permutation_sym f) (in_eq _ _)) as mem.
   pose proof (proj2 (center_law q m a x (proj1 ok) (proj2 ok _ mem)) p) as occ.
   pose proof (sheet_perm q m _ _ f) as e.
   assert (cnt:hits (Sheet q m r) x=hits (Strip q m a++Sheet q m s) x)
     by (apply (proj1 (Permutation_count_occ Nat.eq_dec _ _));exact e).
   rewrite hits_app in cnt. unfold eqN,zero,one in *. lia.
Qed.

Theorem case_law : CaseLaw.
Proof. split;reflexivity. Qed.

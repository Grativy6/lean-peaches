From Stdlib Require Import ZArith Reals Lra Lia Classical_Prop List PeanoNat.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour Bump FineWindows OneAway Survival FineRates NewClock FourKnots FourByThree OneFaded SpareWall ReservePrice.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).

Definition bank (k:nat) : list K := repeat 9 k ++ repeat 11 k ++ repeat 13 k ++ repeat 15 k.
Definition five : list K := [1;5;9;15;21].
Definition LegalMenu (x y:list K) := (forall z,In z x->XWall z) /\ (forall z,In z y->YWall z).
Definition HasPlan (n b t:nat) := exists x y:list K, LegalMenu x y /\ Holds n b x y /\ (length x+length y<=t)%nat.

Theorem outside_law (s:list K) (p:NoDup s) (live:forall z,In z s -> XWall z) (k:(3<=length s)%nat) :
    Three (owns s).
Proof.
 apply sorted_law. intros a b _ _ _. apply NNPP. intros bad.
 assert (sub:incl s [a;b]).
 { intros x m. simpl. apply NNPP. intro no. apply bad. exists x. unfold Use,owns.
   pose proof (live _ m). intuition congruence. }
 pose proof (NoDup_incl_length p sub). simpl in H. lia.
Qed.

Theorem without_law (z:K) {v s:list K} (sub:Sub v s) (none:~owns v z) :
    Sub v (remove z s).
Proof.
 unfold remove,owns in *. induction sub.
 - constructor.
 - simpl. specialize (IHsub none). destruct (Req_EM_T a z). exact IHsub. constructor. assumption.
 - simpl in *. destruct (Req_EM_T a z) as [g|g]. exfalso;tauto. apply keep0. apply IHsub. tauto.
Qed.

Theorem complement_law (k:nat) (s:list K) (w:K) :
    copies w (repeat w k++s)=(k+copies w s)%nat.
Proof. induction k;simpl. reflexivity. destruct (Req_EM_T w w);[lia|tauto]. Qed.
Theorem earlier_law (k:nat) (s:list K) (w z:K) :
    (copies w s<=copies w (repeat z k++s))%nat.
Proof. induction k;simpl;lia. Qed.

Theorem bank_law (k:nat) (z:K) (tag:YWall z) : (k<=copies z (bank k))%nat.
Proof.
  unfold bank. destruct tag as [e|[e|[e|e]]];subst z.
  - rewrite complement_law. lia.
  - eapply Nat.le_trans. 2:apply earlier_law. rewrite complement_law. lia.
  - eapply Nat.le_trans. 2:apply earlier_law. eapply Nat.le_trans. 2:apply earlier_law. rewrite complement_law. lia.
  - eapply Nat.le_trans. 2:apply earlier_law. eapply Nat.le_trans. 2:apply earlier_law.
    eapply Nat.le_trans. 2:apply earlier_law. pose proof (complement_law k [] 15).
    rewrite app_nil_r in H. simpl in H. lia.
Qed.

Theorem labels_law (k:nat) : forall z, In z (bank k) -> YWall z.
Proof.
 unfold bank,YWall. intros z el. rewrite !in_app_iff in el.
 destruct el as [e|[e|[e|e]]];apply repeat_spec in e;tauto.
Qed.
Theorem missing_one (v:list K) (bad:~EveryY (owns v)) : exists z, YWall z /\ ~owns v z.
Proof.
 apply NNPP. intro h. apply bad. unfold EveryY. repeat split;apply NNPP;intro H;apply h.
 - exists 9. unfold YWall. tauto.
 - exists 11. unfold YWall. tauto.
 - exists 13. unfold YWall. tauto.
 - exists 15. unfold YWall. tauto.
Qed.

Theorem plain_law (n b:nat) (h:(8<=n)%nat) (s:list K) (unique:NoDup s)
    (live:forall w,In w s->XWall w) (many:(b+3<=length s)%nat): Holds n b s (bank (S b)).
Proof.
  intros u v su sv size. pose proof (counts su) as ux. pose proof (counts sv) as vy.
  apply (TileChoice.enough_law n h).
  - apply outside_law. exact (distinct su unique). intros z hz. apply live. exact (carried su _ hz). lia.
  - apply NNPP. intros miss. destruct (missing_one v miss) as [z [t m]].
    pose proof (counts (without_law _ sv m)) as f.
    pose proof (proj2 (proj2 (cost_law z (bank (S b))))) as e.
    pose proof (bank_law (S b) z t) as r. lia.
Qed.

Theorem five_law (w:K):In w five <-> FiveX w.
Proof. unfold five,FiveX. simpl. intuition congruence. Qed.
Theorem five_valid : forall w, In w five -> XWall w.
Proof. intros w g. apply five_law in g. unfold FiveX,XWall in *. tauto. Qed.

Theorem fine_law (n b:nat) (high:(12<=n)%nat) (l:(0<b)%nat) (h:(b<=2)%nat):
   Holds n b five (bank b).
Proof.
  intros u v su sv size.
  pose proof (counts su) as ux. pose proof (counts sv) as vy.
  assert (num:length five=5%nat) by reflexivity.
  destruct (classic (EveryY (owns v))) as [ok|ok].
  - apply (TileChoice.enough_law n (ltac:(lia))). 2:exact ok.
    apply outside_law. apply (distinct su). unfold five. repeat constructor;simpl;intuition lra.
    intros z hz. apply five_valid. exact (carried su _ hz). lia.
  - destruct (missing_one v ok) as [z [t m]].
    pose proof (without_law _ sv m) as f. pose proof (counts f) as bnd.
    pose proof (proj2 (proj2 (cost_law z (bank b)))) as e. pose proof (bank_law b z t) as r.
    pose proof (original su (ltac:(lia))) as ax. pose proof (original f (ltac:(lia))) as ay.
    subst u v.
    assert (used:forall w,YWall w->w<>z->owns (remove z (bank b)) w).
    { intros w k ne. unfold owns,remove. apply filter_In. split.
      - unfold bank. rewrite !in_app_iff. destruct b;[lia|]. unfold YWall in k.
        destruct k as [a|[a|[a|a]]];subst w;simpl;tauto.
      - destruct (Req_EM_T w z);[tauto|reflexivity]. }
    intros p q d good x y. apply (Survival.losesY_law n high z p q d good).
    + intros i [wall inc]. exact (x i (conj wall (proj2 (five_law i) inc))).
    + unfold RecordY,cut in *. destruct y as [y0 [y1 [y2 y3]]].
      repeat split;intros [_ ne];first [apply y0|apply y1|apply y2|apply y3];apply used;try assumption;unfold YWall;tauto.
Qed.

Open Scope nat_scope.
Definition cheapest (n b:nat):nat :=
 if le_dec n 11 then 5*b+7 else if Nat.eq_dec b 0 then 7 else if Nat.eq_dec b 1 then 9 else 13.
Theorem price_bound {n b:nat} (h:b<=2) (x y:list K) (ok:Holds n b x y) :
  8<=n /\ cheapest n b<=length x+length y.
Proof.
 split. exact (proj1 (wide_law ok)).
 pose proof (bounds_law ok). unfold cheapest. destruct (le_dec n 11),(Nat.eq_dec b 0),(Nat.eq_dec b 1);lia.
Qed.
Lemma bank_size (k:nat) : length (bank k)=4*k.
Proof. unfold bank. rewrite !length_app,!repeat_length. lia. Qed.

Theorem direct_law (n b:nat) (g:8<=n) (h:b<=2) : HasPlan n b (5*b+7).
Proof.
 assert (pick:exists s:list K, NoDup s /\ (forall w,In w s->XWall w) /\ length s=b+3).
 { destruct b as [|[|[|b]]];try lia.
   - exists [1%R;5%R;9%R]. split. repeat constructor;simpl;intuition lra.
     split;[|reflexivity]. intros w m. apply five_valid. unfold five. simpl in *. tauto.
   - exists [1%R;5%R;9%R;15%R]. split. repeat constructor;simpl;intuition lra.
     split;[|reflexivity]. intros w m. apply five_valid. unfold five. simpl in *. tauto.
   - exists five. split. unfold five;repeat constructor;simpl;intuition lra.
     exact (conj five_valid eq_refl). }
 destruct pick as [s [d [live len]]]. exists s,(bank (S b)). split. exact (conj live (labels_law _)).
 split. apply plain_law;auto;lia. rewrite bank_size,len. lia.
Qed.

Theorem budget_law (n b t:nat) (h:b<=2):
    HasPlan n b t <-> 8<=n /\ cheapest n b<=t.
Proof.
 split.
 - intros [x [y [_ [ok g]]]]. pose proof (price_bound h x y ok). lia.
 - intros [g price]. assert (direct:5*b+7<=t -> HasPlan n b t).
   { intro w. destruct (direct_law n b g h) as [x [y [m [k u]]]].
     exists x,y. split;[assumption|]. split;[assumption|lia]. }
   unfold cheapest in price. destruct (le_dec n 11). apply direct. assumption.
   destruct (Nat.eq_dec b 0). apply direct. lia.
   exists five,(bank b). split. exact (conj five_valid (labels_law _)).
   split. apply fine_law;lia. rewrite bank_size. unfold five. simpl. destruct (Nat.eq_dec b 1);lia.
Qed.

Theorem no_repeat_law {n:nat} {x y:list K} (nd:NoDup y) : ~Holds n 2 x y.
Proof.
 intro h.
 assert (single:forall (v:K) (u:list K), NoDup u->copies v u<=1).
 { intros v u t. induction t as [|z ys f other ih];simpl. lia.
   destruct (Req_EM_T z v) as [e|e]. 2:lia. subst z.
   assert (g:remove v ys=ys).
   { apply (original (proj1 (cost_law v ys))). exact (counts (without_law v (unchanged ys) f)). }
   pose proof (proj2 (proj2 (cost_law v ys))). rewrite g in H. lia. }
 destruct (original_law n) as [_ [_ [a b]]].
 pose proof (double_law h 9%R 11%R 13%R 15%R (ltac:(lra)) a b (fun _ k=>k)).
 pose proof (single 9%R y nd). pose proof (single 11%R y nd). lia.
Qed.

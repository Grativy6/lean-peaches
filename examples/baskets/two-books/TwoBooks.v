From Stdlib Require Import Arith Bool List Lia.
Require Import HeaderData Keep BookData.
Import ListNotations.

(* The two plans differ at steps 8 and 34. Plan suffixes in BookData
   identify the holder of PriceLaw mark 2, not the exception stage. *)
Definition six := [24;26;28;33;34;45].
Definition seven := 8 :: six.
Definition Touch i j := link i j = true \/ link j i = true.
Definition Cross (a b : Plan) i j := Touch i j /\ a i = b j.
Definition PriceHit (c : Plan) i := In i priced /\ c i = 2.
Definition Possible i := exists c, (Via 8 c \/ Via 34 c) /\ PriceHit c i.

Lemma rejectsPair (c : Plan) i j (ok : Proper c 101) (t : Touch i j) : c i <> c j.
Proof.
  destruct t as [x|x]. exact (ok i j x).
  intro e. exact (ok j i x (eq_sym e)).
Qed.

Lemma keptSix (c : Plan) (h : Keeps c) : c 6 = 2.
Proof. exact (f_equal (fun v => nth 5 v 0) h). Qed.

Theorem earlyAvoids (a : Plan) (h : Via 8 a) : a 8 <> 2.
Proof.
  intro bad. destruct h as [sep [_ w]].
  assert (h7 : Fits a 7 3) by exact (w 7 ltac:(lia) ltac:(lia)).
  assert (h8 : Fits a 8 3).
  { intros i l u. destruct (Nat.eq_dec i 8) as [eq|ne].
    subst i. rewrite bad. lia. exact (h7 i l ltac:(lia)). }
  exact (jam a sep h8 (w 34 ltac:(lia) ltac:(lia)) (w 50 ltac:(lia) ltac:(lia))).
Qed.

Theorem lateUses (b : Plan) (h : Via 34 b) : b 8 = 2.
Proof.
  destruct h as [sep [kept w]]. rewrite <- (forced b sep (w 8 ltac:(lia) ltac:(lia))).
  exact (keptSix b kept).
Qed.

Definition test15 := [3;4;6;8;16;17;24;26;28;33;34;35;42;44;45].
Definition missingTwo i j :=
   (link i j || ((1 <=? i) && (i <=? 34) && ((j =? 35) || (j =? 44)))) ||
   ((i =? 6) && ((j =? 8) || existsb (Nat.eqb j) six)).

Theorem mustUse (a : Plan) (h : Via 8 a) : exists i, In i six /\ a i = 2.
Proof.
  destruct (in_dec Nat.eq_dec 2 (map a six)) as [found|absent].
  - apply in_map_iff in found. destruct found as [x [eq mem]]. exists x. auto.
  - pose proof (earlyAvoids a h) as other. destruct h as [sep [kept w]].
    assert (b : Fits a 34 12) by exact (w 34 ltac:(lia) ltac:(lia)).
    assert (d : Fits a 45 14) by exact (w 45 ltac:(lia) ltac:(lia)).
    assert (sound : forall i j, missingTwo i j = true -> a i <> a j).
    { intros i j ok. unfold missingTwo in ok. apply orb_true_iff in ok as [l|r].
      - apply orb_true_iff in l as [e|x]. exact (sep i j e).
        apply andb_true_iff in x as [lr hj]. apply andb_true_iff in lr as [lo hi].
        apply Nat.leb_le in lo,hi. apply orb_true_iff in hj.
        assert (k : j=35 \/ j=44) by (destruct hj; [left|right]; now apply Nat.eqb_eq).
        intro eq. apply (fresh a sep b j k). rewrite <- eq. exact (b i lo hi).
      - apply andb_true_iff in r as [eq mem]. apply Nat.eqb_eq in eq.
        subst i. rewrite (keptSix a kept). intro e.
        apply orb_true_iff in mem as [j8|ms].
        + apply Nat.eqb_eq in j8. subst j. exact (other (eq_sym e)).
        + apply existsb_exists in ms as [u [hu hit]]. apply Nat.eqb_eq in hit. subst u.
          apply absent. rewrite e. now apply in_map. }
    assert (check15 : bench missingTwo test15 45 = true) by (vm_compute; reflexivity).
    unfold bench in check15. apply andb_true_iff in check15 as [pairs lim].
    assert (small : forall i, In i test15 -> a i < 14).
    { intros i mem. rewrite forallb_forall in lim. specialize (lim i mem).
      apply andb_true_iff in lim as [x y]. apply d; now apply Nat.leb_le. }
    pose proof (count missingTwo a test15 14 sound pairs small) as bad.
    change (15 <= 14) in bad. lia.
Qed.

Definition touchB i j := link i j || link j i.
Lemma priceEdges i j (x : In i priced) (y : In j priced) (ne : i <> j) : Touch i j.
Proof.
  assert (h : forallb (fun u => forallb (fun v => (u =? v) || touchB u v) priced) priced = true)
    by (vm_compute;reflexivity).
  rewrite forallb_forall in h. specialize (h i x). rewrite forallb_forall in h. specialize (h j y).
  apply orb_true_iff in h as [hit|ok].
  - apply Nat.eqb_eq in hit. contradiction.
  - exact (proj1 (orb_true_iff _ _) ok).
Qed.
Lemma sixInside i (h : In i six) : In i priced /\ i <> 8.
Proof. unfold six in h. simpl in h. repeat (destruct h as [h|h]; [subst i; split; [simpl; tauto|lia]|]). contradiction. Qed.

Lemma uniquePrice a i j (h : Proper a 101) (x : PriceHit a i) (y : PriceHit a j) : i=j.
Proof.
  destruct (Nat.eq_dec i j) as [eq|ne]. exact eq. exfalso.
  apply (rejectsPair a i j h (priceEdges i j (proj1 x) (proj1 y) ne)).
  now rewrite (proj2 x),(proj2 y).
Qed.

Theorem inevitable a b (ha : Via 8 a) (hb : Via 34 b) :
  exists i, In i six /\ PriceHit a i /\ PriceHit b 8 /\ Cross a b i 8.
Proof.
  destruct (mustUse a ha) as [i [m eq]]. destruct (sixInside i m) as [hit ne].
  assert (p : In 8 priced) by (simpl; tauto).
  pose proof (lateUses b hb) as val.
  exists i. unfold PriceHit,Cross. repeat split; try assumption.
  - exact (priceEdges i 8 hit p ne).
  - now rewrite eq,val.
Qed.

Definition west := stamp plan34.
Definition east := stamp plan8.
Theorem westWorks : Via 8 west.
Proof. apply accepted. vm_compute. reflexivity. Qed.
Theorem eastWorks : Via 34 east.
Proof. apply accepted. vm_compute. reflexivity. Qed.

Theorem alternatives i : Possible i <-> In i seven.
Proof.
  split.
  - intros [c [[e|l] pc]].
    + destruct (mustUse c e) as [j [m eq]].
      assert (same : i=j) by exact (uniquePrice c i j (proj1 e) pc (conj (proj1 (sixInside _ m)) eq)).
      subst i. now right.
    + assert (p : In 8 priced) by (simpl;tauto).
      assert (same : i=8) by exact (uniquePrice c i 8 (proj1 l) pc (conj p (lateUses _ l))).
      subst i. now left.
  - intro m. change (In i [8;24;26;28;33;34;45]) in m.
    simpl in m. destruct m as [m|[m|[m|[m|[m|[m|[m|m]]]]]]]; try contradiction; subst i.
    + exists east. split. right. exact eastWorks. split. simpl;tauto. reflexivity.
    + exists (stamp plan24). split. left. apply accepted. vm_compute. reflexivity. split. simpl;tauto. reflexivity.
    + exists (stamp plan26). split. left. apply accepted. vm_compute. reflexivity. split. simpl;tauto. reflexivity.
    + exists (stamp plan28). split. left. apply accepted. vm_compute. reflexivity. split. simpl;tauto. reflexivity.
    + exists (stamp plan33). split. left. apply accepted. vm_compute. reflexivity. split. simpl;tauto. reflexivity.
    + exists west. split. left. exact westWorks. split. simpl;tauto. reflexivity.
    + exists (stamp plan45). split. left. apply accepted. vm_compute. reflexivity. split. simpl;tauto. reflexivity.
Qed.

(* Replace just the mark of B34. If there is no cross-book clash there,
   the mixed plan would have to pass all three forbidden caps. *)
Theorem transfer a b (ha : Via 8 a) (hb : Via 34 b) :
   (forall j, ~ Cross a b 34 j) -> False.
Proof.
  intro safe. set (c := fun i => if i =? 34 then a 34 else b i).
  destruct ha as [_ [_ wa]]. destruct hb as [s [_ wb]].
  assert (sep : Proper c 101).
  { intros i j hit eq. unfold c in eq. destruct (i =? 34) eqn:ei; destruct (j =? 34) eqn:ej.
    - apply Nat.eqb_eq in ei,ej. subst. exact (s _ _ hit eq_refl).
    - apply Nat.eqb_eq in ei. subst i. exact (safe j (conj (or_introl hit) eq)).
    - apply Nat.eqb_eq in ej. subst j. exact (safe i (conj (or_intror hit) (eq_sym eq))).
    - exact (s _ _ hit eq). }
  assert (a34 : a 34 < 12) by exact (wa 34 ltac:(lia) ltac:(lia) 34 ltac:(lia) ltac:(lia)).
  assert (b33 : Fits b 33 12) by exact (wb 33 ltac:(lia) ltac:(lia)).
  apply (jam c sep).
  - intros i l u. unfold c. rewrite (proj2 (Nat.eqb_neq i 34) ltac:(lia)).
    exact (wb 8 ltac:(lia) ltac:(lia) i l u).
  - intros i l u. unfold c. destruct (i =? 34) eqn:eq. exact a34.
    apply Nat.eqb_neq in eq. exact (b33 i l ltac:(lia)).
  - intros i l u. unfold c. destruct (i =? 34). lia.
    exact (wb 50 ltac:(lia) ltac:(lia) i l u).
Qed.

Definition tight (a b : Plan) :=
  forallb (fun j => forallb (fun i => negb (a i =? b j) &&
    (negb (a j =? b i) || ((j =? 34) && (i =? 8)))) (nth j prior [])) (ids 101).

Lemma tested (i j : nat) (e : link i j = true) :
  west i <> east j /\ (west j <> east i \/ (j=34 /\ i=8)).
Proof.
  assert (h : tight west east = true) by (vm_compute;reflexivity).
  unfold link,Edge in e. apply andb_true_iff in e as [xy hit].
  apply andb_true_iff in xy as [l u]. apply Nat.leb_le in l,u.
  apply existsb_exists in hit as [x [mem eq]]. apply Nat.eqb_eq in eq. subst x.
  unfold tight in h. rewrite forallb_forall in h.
  specialize (h j ltac:(unfold ids; apply in_seq; lia)).
  rewrite forallb_forall in h. specialize (h i mem).
  apply andb_true_iff in h as [a b]. split. now apply Nat.eqb_neq,negb_true_iff.
  apply orb_true_iff in b as [one|two].
  - left. now apply Nat.eqb_neq,negb_true_iff.
  - right. apply andb_true_iff in two as [r s]. split; now apply Nat.eqb_eq.
Qed.

Theorem pairOnly i j : Cross west east i j <-> i=34 /\ j=8.
Proof.
  split.
  - intros [[h|h] same].
    + exfalso. exact (proj1 (tested _ _ h) same).
    + destruct (proj2 (tested _ _ h)) as [ne|ok]. contradiction. assumption.
  - intros [ei ej]. subst. split. right. reflexivity. reflexivity.
Qed.

Definition Dictionary := nat -> list nat.
Definition Agrees (d : Dictionary) :=
  d 0 = priced /\
  (forall k, In 34 (d k) -> In 8 (d k) -> k=0) /\
  (forall i j, Touch i j <-> i<>j /\ exists k, In i (d k) /\ In j (d k)).
Definition Dispute (d : Dictionary) (a b : Plan) (k t : nat) :=
  exists i j, In i (d k) /\ In j (d k) /\ i<>j /\ a i = t /\ b j = t.

Theorem fixedSlip d (hd : Agrees d) a b (ha : Via 8 a) (hb : Via 34 b) : Dispute d a b 0 2.
Proof.
  destruct (inevitable a b ha hb) as [i [m [x [y _]]]].
  exists i,8. rewrite (proj1 hd). repeat split.
  - exact (proj1 x).
  - exact (proj1 y).
  - exact (proj2 (sixInside i m)).
  - exact (proj2 x).
  - exact (proj2 y).
Qed.

Theorem singletonForcesOwners d (hd : Agrees d) a b (ha : Via 8 a) (hb : Via 34 b)
  (one : forall k t, Dispute d a b k t -> k=0 /\ t=2) : PriceHit a 34 /\ PriceHit b 8.
Proof.
  assert (price : a 34 = 2).
  { destruct (Nat.eq_dec (a 34) 2) as [eq|ne]. exact eq. exfalso.
    apply (transfer a b ha hb). intros j [edge same].
    destruct (proj1 (proj2 (proj2 hd) _ _) edge) as [dif [k [x y]]].
    apply ne. exact (proj2 (one k (a 34) (ex_intro _ 34 (ex_intro _ j
      (conj x (conj y (conj dif (conj eq_refl (eq_sym same))))))))). }
  split. split. simpl;tauto. assumption. split. simpl;tauto. exact (lateUses b hb).
Qed.

Theorem minimum d (hd : Agrees d) u v :
  (exists a b, Via 8 a /\ Via 34 b /\ forall k t, Dispute d a b k t <-> k=u /\ t=v)
    <-> u=0 /\ v=2.
Proof.
  split.
  - intros [a [b [x [y z]]]].
    destruct (proj1 (z 0 2) (fixedSlip d hd a b x y)) as [q r]. auto.
  - intros [x y]. subst u v. exists west,east. split. exact westWorks. split. exact eastWorks.
    intros k t. split.
    + intros [i [j [m [n [ne [s r]]]]]].
      assert (e : Touch i j) by (apply (proj2 (proj2 hd)); split; [assumption|exists k;auto]).
      destruct (proj1 (pairOnly i j) (conj e (eq_trans s (eq_sym r)))) as [ei ej].
      subst i j. split. exact (proj1 (proj2 hd) _ m n). symmetry. exact s.
    + intros [eq1 eq2]. subst k t. exact (fixedSlip d hd west east westWorks eastWorks).
Qed.

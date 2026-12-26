From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Lamp Palette.
Import ListNotations.

Definition someTape (p : Tape -> Prop) := exists xs, p xs.
Definition eqStep (p s q t : Tape) := p = q /\ s = t.
Definition mulN (a b : nat) := a*b.
Definition cube (n : nat) := 3^n.
Definition litNum (x : bool) := if x then 1 else 0.
Fixpoint splice (n a b z : nat) : Prop :=
  match n with
  | 0 => z = 0
  | S k => (z mod 2 = a mod 2 \/ z mod 2 = b mod 2) /\ splice k (a/2) (b/2) (z/2)
  end.
Fixpoint fill (xs : Tape) (m : nat) : Tape :=
  match xs with
  | [] => []
  | once::ys => once::fill ys m
  | _::ys => (if Nat.eqb (m mod 2) 0 then fresh else spent)::fill ys (m/2)
  end.
Fixpoint widthOf (xs : Tape) : nat :=
  match xs with
  | [] => 0
  | once::ys => widthOf ys
  | _::ys => S (widthOf ys)
  end.
Fixpoint spentSomewhere (xs : Tape) : bool :=
  match xs with [] => false | spent::_ => true | _::ys => spentSomewhere ys end.
Definition front (x : Stage) (xs : Tape) := x::xs.
Fixpoint ledgers (n : nat) : list Tape :=
  match n with
  | 0 => [[]]
  | S k => (map (front fresh) (ledgers k) ++ map (front once) (ledgers k)) ++
           map (front spent) (ledgers k)
  end.
Definition cards (n : nat) := filter spentSomewhere (ledgers n).
Definition present (n : nat) (x : Tape) := In x (cards n).
Definition noRepeat (n : nat) := NoDup (cards n).
Definition cardCount (n : nat) := length (cards n).

Definition Active : Tape -> Tape -> Tape :=
fun p s => atCell p once s
.

Definition Wires : nat -> Tape -> Tape -> Tape -> Prop :=
fun n a b z => both (either (sameOld z a) (sameOld z b))
  (both (Pick (Visits a) (Visits b) (Visits z)) (splice n (field a) (field b) (field z)))
.

Definition Robust : Tape -> Stage -> Tape -> Prop :=
fun p x s => allTape (fun z => implies (eqN (size z) (size (Active p s)))
  (implies (Wires (size z) (Active p s) (atCell p x s) z)
    (either (eqT z (Active p s)) (eqT z (atCell p x s)))))
.

Definition RealStep : Tape -> Stage -> Tape -> Prop :=
fun p x s => both (eqB (oldBit x) off) (Robust p x s)
.

Definition Position : Tape -> Tape -> Tape -> Prop :=
fun p s z => both (RealStep p fresh s) (eqT z (atCell p spent s))
.

Definition MarkLaw : Prop :=
allTape (fun a => both (ltN (field a) (power (size a)))
  (eqN (Assign (size a) a) (addN (mulN (litNum (Visits a)) (power (size a))) (field a))))
.

Definition WireLaw : Prop :=
allTape (fun p => allTape (fun s => allStage (fun x => implies (eqB (oldBit x) off)
  (iffP (Robust p x s) (eqN (field (Active p s)) (field (atCell p x s)))))))
.

Definition RightLaw : Prop :=
allTape (fun p => allTape (fun s => allStage (fun x => iffP (RealStep p x s)
  (both (eqS x fresh) (eqB (spentSomewhere s) off)))))
.

Definition SecondLaw : Prop :=
allTape (fun p => allTape (fun s => deny (Robust p spent s)))
.

Definition SendLaw : Prop :=
allTape (fun p => allTape (fun s => allStage (fun x => implies (RealStep p x s)
  (both (eqS x fresh) (present (size (Active p s)) (atCell p spent s))))))
.

Definition BackLaw : Prop :=
allN (fun n => allTape (fun z => implies (present n z)
  (someTape (fun p => someTape (fun s => both (eqN (size (Active p s)) n)
    (Position p s z))))))
.

Definition UniqueLaw : Prop :=
allTape (fun z => allTape (fun p => allTape (fun s => allTape (fun q => allTape (fun t =>
  implies (Position p s z) (implies (Position q t z) (eqStep p s q t)))))))
.

Definition CountLaw : Prop :=
allN (fun n => both (noRepeat n) (eqN (addN (cardCount n) (power n)) (cube n)))
.

Theorem mark_law : MarkLaw.
Proof.
  intro x. split.
  - exact (proj2 (payload_law _) x eq_refl).
  - unfold eqN,Assign,addN,choose,litNum,zero,mulN. destruct (Visits x);lia.
Qed.

Lemma div_bit (a : nat) : a = 2*(a/2) + a mod 2.
Proof. apply Nat.div_mod. discriminate. Qed.

Lemma sp_same n a z (h : splice n a a z) (b : a<power n) : z=a.
Proof.
  unfold power in b. revert a z h b.
  induction n as [|k ih]; intros a z h b.
  - change (a<1) in b. change (z=0) in h. lia.
  - destruct h as [[e|e] d]; rewrite Nat.pow_succ_r in b by lia;
      pose proof (ih _ _ d ltac:(apply Nat.Div0.div_lt_upper_bound;lia));
      pose proof (div_bit a);pose proof (div_bit z);lia.
Qed.

Lemma sp_left n a (b : a<power n) c : splice n a c a.
Proof.
  unfold power in b. revert a c b. induction n as [|k ih];intros a c b.
  - change (a<1) in b. change (a=0). lia.
  - split; [left;reflexivity|]. apply ih. rewrite Nat.pow_succ_r in b by lia.
    apply Nat.Div0.div_lt_upper_bound;lia.
Qed.

Lemma width_field xs : field xs < power (widthOf xs).
Proof.
  unfold power. induction xs as [|x xs ih].
  - exact (Nat.lt_0_succ 0).
  - destruct x; cbn [widthOf field]; try exact ih; rewrite Nat.pow_succ_r by lia;lia.
Qed.

Lemma restore xs a (h : a < power (widthOf xs)) :
   sameOld (fill xs a) xs /\ field (fill xs a) = a.
Proof.
  unfold sameOld,power in *. revert a h. induction xs as [|x xs ih]; intros a h.
  - change (a<1) in h. cbn [field fill map]. split;[reflexivity|lia].
  - destruct x.
    2: { destruct (ih _ h) as [u v]. split;[exact (f_equal (cons true) u)|exact v]. }
    all: cbn [widthOf] in h; rewrite Nat.pow_succ_r in h by lia;
      destruct (ih (a/2) ltac:(apply Nat.Div0.div_lt_upper_bound;lia)) as [u v];
      cbn [fill]; pose proof (div_bit a) as div; pose proof (Nat.mod_upper_bound a 2 ltac:(lia)) as md;
      destruct (Nat.eqb (a mod 2) 0) eqn:e; cbn [field map]; rewrite u,v;
      (apply Nat.eqb_eq in e || apply Nat.eqb_neq in e); split; (reflexivity || lia).
Qed.

Lemma old_info a z (e : sameOld z a) : size z = size a /\ Visits z = Visits a.
Proof.
  split.
  - unfold size. now apply (f_equal (@length bool)) in e; rewrite !length_map in e.
  - exact (visits_eq z a e).
Qed.

Lemma width_step p s x (h : oldBit x=false) :
  widthOf (atCell p x s) = S (widthOf (Active p s)).
Proof.
  unfold Active,atCell. induction p as [|a p ih].
  - destruct x; first [reflexivity|discriminate].
  - destruct a; cbn [app widthOf]; rewrite ih; reflexivity.
Qed.

Lemma old_diff p s x (h : oldBit x=false) : ~sameOld (Active p s) (atCell p x s).
Proof.
  unfold sameOld,Active,atCell. rewrite !map_app. intro e.
  apply app_inv_head in e. cbn [map] in e. rewrite h in e. discriminate.
Qed.

Theorem wire_law : WireLaw.
Proof.
  intros p s x h.
  assert (len : size (atCell p x s)=size (Active p s)).
  { unfold Active,size,atCell. rewrite !length_app. reflexivity. }
  split.
  - intro r.
    pose proof (width_field (Active p s)) as b.
    assert (big : field (Active p s) < power (widthOf (atCell p x s))).
    { rewrite (width_step p s x h). unfold power in *. rewrite Nat.pow_succ_r by lia. lia. }
    destruct (restore _ _ big) as [o e].
    destruct (old_info _ _ o) as [l t].
    assert (w : splice (size (fill (atCell p x s) (field (Active p s))))
      (field (Active p s)) (field (atCell p x s)) (field (fill (atCell p x s) (field (Active p s))))).
    { rewrite l,len,e. apply sp_left. exact (proj1 (mark_law _)). }
    destruct (r _ (eq_trans l len) (conj (or_intror o) (conj (or_intror t) w))) as [k|k].
    + unfold eqT in k. rewrite k in o. elim (old_diff p s x h o).
    + exact (eq_trans (eq_sym e) (f_equal field k)).
  - intros e z hz [q [_ w]]. unfold eqN in e,hz. rewrite hz,<- e in w.
    pose proof (sp_same _ _ _ w (proj1 (mark_law _))) as f.
    destruct q as [a|a].
    + left. exact (proj1 (payload_law _) _ _ hz eq_refl a f).
    + right. exact (proj1 (payload_law _) _ _ hz len a (eq_trans f e)).
Qed.

Lemma tail_zero s : field s=0 <-> spentSomewhere s=false.
Proof.
  induction s as [|x s ih]; [split;reflexivity|].
  destruct x; cbn [field spentSomewhere].
  - rewrite <- ih. lia.
  - exact ih.
  - split; [lia|discriminate].
Qed.

Lemma cancel p a b : field (p++a) = field (p++b) <-> field a = field b.
Proof.
  induction p as [|x p ih]; [reflexivity|].
  rewrite <- ih. destruct x; cbn [app field]; lia.
Qed.

Theorem right_law : RightLaw.
Proof.
  intros p s x. split.
  - intros [h r]. pose proof (proj1 (wire_law p s x h) r) as eq.
    pose proof (proj1 (cancel p (once::s) (x::s)) eq) as a.
    destruct x.
    + split; [reflexivity|]. apply (proj1 (tail_zero s)). cbn [field] in a. lia.
    + discriminate.
    + cbn [field] in a. lia.
  - intros [hx c]. unfold eqS in hx. subst x. split; [reflexivity|].
    apply (proj2 (wire_law p s fresh eq_refl)). apply (proj2 (cancel p (once::s) (fresh::s))).
    cbn [field]. rewrite (proj2 (tail_zero s) c). reflexivity.
Qed.

Theorem second_law : SecondLaw.
Proof.
  intros p s r. pose proof (proj1 (proj1 (right_law p s spent) (conj eq_refl r))) as h.
  discriminate.
Qed.

Lemma seen_mem x : spentSomewhere x=true <-> In spent x.
Proof.
  induction x as [|a x ih];[cbn; intuition discriminate|].
  destruct a; cbn [spentSomewhere In];rewrite <- ih;intuition discriminate.
Qed.

Lemma all_mem x n : In x (ledgers n) <-> size x=n.
Proof.
  unfold size. revert x. induction n as [|k ih];intros x.
  - destruct x; cbn; intuition discriminate.
  - cbn [ledgers]. rewrite !in_app_iff,!in_map_iff.
    split.
    + intros [[[y [e d]]|[y [e d]]]|[y [e d]]]; subst x;
        apply ih in d;cbn [front length];now rewrite d.
    + destruct x as [|a x];[discriminate|].
      cbn [length]. intro e. injection e as e. apply ih in e.
      destruct a;[left;left|left;right|right]; exists x; auto.
Qed.

Theorem send_law : SendLaw.
Proof.
  intros p s x h. split;[exact (proj1 (proj1 (right_law p s x) h))|].
  apply filter_In. split.
  - apply all_mem. unfold size,Active,atCell. rewrite !length_app. reflexivity.
  - apply seen_mem. apply in_or_app. right. left. reflexivity.
Qed.

Lemma last_split z (h : In spent z) :
  exists p s, z=atCell p spent s /\ spentSomewhere s=false.
Proof.
  induction z as [|x z ih]; [contradiction|].
  destruct (spentSomewhere z) eqn:b.
  - destruct (ih (proj1 (seen_mem _) b)) as [p [s [e t]]].
    exists (x::p),s. subst z. auto.
  - destruct h as [e|m].
    + exists [],z. subst x. auto.
    + rewrite (proj2 (seen_mem z) m) in b. discriminate.
Qed.

Theorem back_law : BackLaw.
Proof.
  intros n z h. unfold present,cards in h. apply filter_In in h. destruct h as [e y].
  apply all_mem in e. destruct (last_split z (proj1 (seen_mem _) y)) as [p [s [k f]]].
  subst z. exists p,s. split.
  - unfold Active,size,eqN,atCell in *. rewrite length_app in *. exact e.
  - split; [apply (proj2 (right_law _ _ _));split|]; first [reflexivity|assumption].
Qed.

Lemma last_unique p s q t (e : atCell p spent s=atCell q spent t)
    (h : spentSomewhere s=false) (g : spentSomewhere t=false) :
    p=q /\ s=t.
Proof.
  unfold atCell in e. revert q e.
  induction p as [|a p ih]; intros [|b q] e;cbn [app] in e.
  - inversion e. auto.
  - injection e as _ k. subst s.
    pose proof (proj2 (seen_mem (q++spent::t)) (in_or_app q (spent::t) spent (or_intror (or_introl eq_refl)))) as w.
    congruence.
  - injection e as _ k. subst t.
    pose proof (proj2 (seen_mem (p++spent::s)) (in_or_app p (spent::s) spent (or_intror (or_introl eq_refl)))) as w.
    congruence.
  - injection e as aeq teq. destruct (ih q teq) as [u v]. subst. auto.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros z p s q t [a e] [b f].
  exact (last_unique p s q t (eq_trans (eq_sym e) f)
     (proj2 (proj1 (right_law _ _ _) a)) (proj2 (proj1 (right_law _ _ _) b))).
Qed.

Lemma unique_front a l (h : NoDup l) : NoDup (map (front a) l).
Proof.
  induction h as [|x l ne h ih]; [constructor|].
  cbn [map]. constructor; [|exact ih].
  intro e. apply in_map_iff in e. destruct e as [y [e mem]].
  unfold front in e. injection e as e. subst. contradiction.
Qed.

Lemma distinct_front a b l (h : a<>b) :
    forall x, In x (map (front a) l) -> ~ In x (map (front b) l).
Proof.
  intros x m g. apply in_map_iff in m,g. destruct m as [u [e _]]. destruct g as [v [d _]].
  unfold front in *. congruence.
Qed.

Lemma no_repeats n : NoDup (ledgers n).
Proof.
  induction n as [|k ih].
  - cbn. repeat constructor; simpl;auto.
  - cbn [ledgers]. apply NoDup_app.
    + apply NoDup_app; try (apply unique_front;assumption).
      apply distinct_front. discriminate.
    + apply unique_front. exact ih.
    + intros x mem. apply in_app_iff in mem. destruct mem as [a|a].
      * exact (distinct_front fresh spent _ ltac:(discriminate) x a).
      * exact (distinct_front once spent _ ltac:(discriminate) x a).
Qed.

Lemma sizes n : length (ledgers n)=3^n /\ length (cards n)+2^n=3^n.
Proof.
  induction n as [|k [tot good]]; [split;reflexivity|].
  unfold cards in *. cbn [ledgers]. rewrite !length_app,!length_map.
  rewrite !filter_app,!filter_map_swap,!length_app,!length_map.
  cbn [spentSomewhere front]. rewrite filter_true.
  change (length (filter (fun a : Tape => spentSomewhere a) (ledgers k))+2^k=3^k) in good.
  rewrite !Nat.pow_succ_r by lia. lia.
Qed.

Theorem count_law : CountLaw.
Proof.
  intro n. split.
  - apply NoDup_filter. exact (no_repeats n).
  - exact (proj2 (sizes n)).
Qed.

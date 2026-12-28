From Stdlib Require Import Arith Lia Bool List.
Require PaceCut.

(* A history uses only the first h positions. Readers see equal words when all
   h positions agree. This includes different extensions beyond the last bit. *)
Definition History := nat -> bool.
Definition marked (h : nat) (w : History) :=
  0 < h /\ w 0=true /\ exists i, i<h /\ w i=false.
Definition coverage (n h : nat) :=
  n < h /\ forall p : History, exists w, marked h w /\ forall i, i<n -> w (S i) = p i.
Definition edge (h : nat) (w : History) (i : nat) :=
  w (i mod h) && negb (w ((i+1) mod h)).
Definition rotated (h : nat) (w : History) (s : nat) (u : History) :=
  forall i, i<h -> u i = w ((s+i) mod h).
Definition correct (h : nat) (F : History -> nat) :=
  forall w, marked h w -> F w < h /\ edge h w (F w)=true /\
    forall s, s<h -> w s=true -> forall u, rotated h w s u ->
      (s+F u) mod h=F w.
Definition reader (h : nat) := exists F, correct h F.
Definition handoff (n h : nat) := coverage n h /\ reader h.
Definition earliest (n h : nat) := handoff n h /\ forall j, handoff n j -> h <= j.
Definition prime (h : nat) := 2 <= h /\ forall k, 2 <= k -> k < h -> ~ Nat.divide k h.
Definition allN (p : nat -> Prop) := forall n, p n.
Definition iffP (p q : Prop) := p <-> q.
Definition both (p q : Prop) := p /\ q.
Definition deny (p : Prop) := ~p.
Definition soon (n h : nat) := n+1<h.
Definition seen := PaceCut.Visible.
Definition timely := PaceCut.First.
Definition noPace (h : nat) := ~ exists r f, r < h /\ 0 < f /\ f <= r /\ f+1 < h.

Fixpoint record (w : History) (k : nat) : nat * nat :=
  match k with
  | 0 => (0,0)
  | S t => let past := record w t in
           if w (S t) then (fst past + 1,S t) else past
  end.
Definition anyHistory (p : History -> Prop) := exists w, p w.
Definition composite := PaceCut.Factor.
Definition large (h : nat) := 4<h.
Definition ready (h : nat) (w : History) :=
  let p := record w (h-1) in
  w 0=true /\ 0<fst p /\ fst p <= snd p /\ snd p<h /\ fst p+1<h /\
  exists i, i<h /\ w i=false.
Definition quiet (h : nat) (w : History) :=
  let p := record w (h-1) in fst p * h = (fst p+1) * snd p.
Definition twins (h : nat) (w : History) := exists d, d < h /\ 0 < d /\
  forall i, i<h -> w ((d+i) mod h) = w i.
Definition onceAround (i : nat) := (i =? 0) || (i =? 1) || (i =? 4).
Definition twiceAround (i : nat) := (i =? 0) || (i =? 1) || (i =? 3) || (i =? 4).

Definition TranslateLaw : Prop :=
  allN (fun n => allN (fun h =>
    iffP (handoff n h) (both (soon n h) (prime h))))
.

Definition ReaderLaw : Prop :=
  allN (fun h => iffP (reader h) (seen h))
.

Definition JointLaw : Prop :=
  allN (fun n => allN (fun h =>
    iffP (handoff n h) (both (soon n h) (seen h))))
.

Definition FirstLaw : Prop :=
  both (earliest 16 19) (timely 17 19)
.

Definition EmptyLaw : Prop :=
  both (noPace 2) (both (seen 2) (handoff 0 2))
.

Definition SeventeenLaw : Prop :=
  both (seen 17) (both (reader 17) (deny (handoff 16 17)))
.

Definition SixLaw : Prop :=
  both (both (ready 6 onceAround) (both (quiet 6 onceAround) (deny (twins 6 onceAround))))
       (both (ready 6 twiceAround) (both (deny (quiet 6 twiceAround)) (twins 6 twiceAround)))
.

Definition LaterLaw : Prop :=
  both (handoff 16 23) (deny (earliest 16 23))
.

Definition ClockOnlyLaw : Prop :=
  allN (fun h => iffP
    (anyHistory (fun w => both (ready h w) (both (quiet h w) (deny (twins h w)))))
    (both (large h) (composite h)))
.

Definition RingOnlyLaw : Prop :=
  allN (fun h => iffP
    (anyHistory (fun w => both (ready h w) (both (deny (quiet h w)) (twins h w))))
    (both (large h) (composite h)))
.

Lemma room (n h : nat) : coverage n h <-> n+1<h.
Proof.
  split.
  - intros [nh fill].
    destruct (fill (fun _ => true)) as [w [[_ [start [i [ih dark]]]] agree]].
    destruct i as [|j]; [congruence|].
    destruct (lt_dec j n) as [l|l]; [specialize (agree j l);congruence|lia].
  - intro H. split; [lia|]. intro p.
    exists (fun i => match i with 0 => true | S j => if j <? n then p j else false end).
    split.
    + split; [lia|]. split; [reflexivity|].
      exists (S n). split; [lia|]. now rewrite Nat.ltb_irrefl.
    + intros i hi. now rewrite (proj2 (Nat.ltb_lt i n) hi).
Qed.

Lemma bound (x h : nat) (pos : 0<h) : x mod h < h.
Proof.
  apply Nat.mod_upper_bound. lia.
Qed.

Lemma wrap (h i : nat) : (i+h) mod h = i mod h.
Proof.
  replace (i+h) with (i+1*h) by lia. apply Nat.Div0.mod_add.
Qed.

Lemma reach (h s i : nat) (hs : s<h) (hi : i<h) :
    exists j, j<h /\ (s+j) mod h=i.
Proof.
  exists ((h-s+i) mod h). split; [apply bound; lia|].
  rewrite Nat.Div0.add_mod_idemp_r.
  replace (s+(h-s+i)) with (i+h) by lia.
  rewrite wrap, Nat.mod_small; lia.
Qed.

Lemma no_fixed (h s i : nat) (hs : s<h) (hi : i<h) (e : (s+i) mod h=i) : s=0.
Proof.
  destruct (lt_dec (s+i) h) as [l|l].
  - rewrite Nat.mod_small in e by lia. lia.
  - replace (s+i) with (s+i-h+h) in e by lia. rewrite wrap, Nat.mod_small in e by lia. lia.
Qed.

Definition period (h : nat) (w : History) (d : nat) :=
  forall i, w ((i+d) mod h)=w (i mod h).

Lemma iterate (h d : nat) (w : History) (p : period h w d) :
    forall i k, w ((i+k*d) mod h)=w (i mod h).
Proof.
  intros i k. induction k as [|k ih].
  - now replace (i+0*d) with i by lia.
  - replace (i+S k*d) with (i+k*d+d) by lia. now rewrite p.
Qed.

(* A shorter period gives a still shorter remainder, or a proper factor. *)
Lemma rigid (h : nat) (w : History) (m : marked h w) (v : seen h) :
    forall d, d<h -> period h w d -> d=0.
Proof.
  destruct m as [hh [start [u [hu dark]]]].
  intro d. induction d as [d ih] using lt_wf_ind. intros small p.
  destruct (Nat.eq_dec d 0) as [z|z]; [exact z|].
  destruct (Nat.eq_dec d 1) as [one|one].
  - subst d. pose proof (iterate h 1 w p 0 u) as E.
    replace (0+u*1) with u in E by lia. rewrite !Nat.mod_small in E by lia. congruence.
  - pose proof (Nat.div_mod h d z) as D.
    assert (smaller : h mod d < d) by (apply bound; lia).
    assert (step : period h w (h mod d)).
    { intro i. rewrite <- (iterate h d w p (i+h mod d) (h/d)).
      replace (i+h mod d+h/d*d) with (i+h) by nia. now rewrite wrap. }
    specialize (ih (h mod d) smaller ltac:(lia) step).
    exfalso. apply (proj1 (PaceCut.ordinary_law h) v).
    exists d,(h/d). unfold PaceCut.both, PaceCut.leN, PaceCut.two, PaceCut.eqN, PaceCut.timesN.
    repeat split; nia.
Qed.

Fixpoint view (h : nat) (w : History) (s k : nat) : nat :=
  match k with
  | 0 => 0
  | S j => 2*view h w s j + (if w ((s+j) mod h) then 1 else 0)
  end.

Lemma view_inj (h : nat) (w : History) (a b : nat) :
  forall k, view h w a k=view h w b k ->
  forall i, i<k -> w ((a+i) mod h)=w ((b+i) mod h).
Proof.
  induction k as [|j ih]; intros E i hi; [lia|].
  cbn [view] in E.
  destruct (Nat.eq_dec i j) as [eq|ne].
  - subst i. destruct (w ((a+j) mod h)),(w ((b+j) mod h)); try reflexivity; lia.
  - apply ih; [destruct (w ((a+j) mod h)),(w ((b+j) mod h))|]; lia.
Qed.

Lemma unique_view (h : nat) (w : History) (m : marked h w) (v : seen h)
    (a b : nat) (ha : a<h) (hb : b<h) (e : view h w a h=view h w b h) : a=b.
Proof.
  destruct (reach h a b ha hb) as [d [hd E]].
  assert (step : period h w d).
  { intro i. destruct (reach h a (i mod h) ha (bound i h ltac:(lia))) as [j [hj J]].
    pose proof (view_inj h w a b h e j hj) as V.
    rewrite <- Nat.Div0.add_mod_idemp_l, <- J, Nat.Div0.add_mod_idemp_l.
    replace (a+j+d) with (a+d+j) by lia.
    rewrite <- (Nat.Div0.add_mod_idemp_l (a+d) j h), E. exact (eq_sym V). }
  pose proof (rigid h w m v d hd step). subst d.
  rewrite Nat.add_0_r, Nat.mod_small in E by lia. exact E.
Qed.

Lemma edge_exists (h : nat) (w : History) (m : marked h w) :
    exists i, i<h /\ edge h w i=true.
Proof.
  destruct m as [hh [start [t [ht dark]]]].
  induction t as [|t ih]; [congruence|].
  destruct (w t) eqn:E.
  - exists t. split; [lia|]. unfold edge.
    rewrite !Nat.mod_small by lia. replace (t+1) with (S t) by lia.
    now rewrite E,dark.
  - apply ih; [lia|reflexivity].
Qed.

(* Pick an eligible boundary with least binary view, breaking a tie by
   the current address. Later we prove when no such tie can occur. *)
Fixpoint select (h : nat) (w : History) (n : nat) :=
  match n with
  | 0 => 0
  | S j =>
    let p:=select h w j in
    if edge h w j && (negb (edge h w p) || (view h w j h <=? view h w p h))
    then j else p
  end.

Lemma range_select (h : nat) (w : History) (n : nat) : 0<n -> select h w n < n.
Proof.
  induction n as [|j ih]; [lia|]. intro H.
  cbn [select]. destruct (_ && _)%bool; [lia|].
  destruct j; [cbn [select]; lia|lia].
Qed.

Lemma best (h : nat) (w : History) (n : nat) :
    forall i, i<n -> edge h w i=true ->
      edge h w (select h w n)=true /\ view h w (select h w n) h <= view h w i h.
Proof.
  induction n as [|j ih]; intros i hi ok; [lia|].
  cbn [select]. set (p:=select h w j) in *.
  destruct (edge h w j) eqn:E; cbn [andb].
  - destruct (edge h w p) eqn:F; cbn [negb orb].
    + destruct (view h w j h <=? view h w p h) eqn:V.
      * apply Nat.leb_le in V. split; [exact E|].
        destruct (Nat.eq_dec i j) as [eq|ne]; [subst; lia|].
        specialize (ih i ltac:(lia) ok). lia.
      * apply Nat.leb_gt in V. split; [exact F|].
        destruct (Nat.eq_dec i j) as [eq|ne]; [subst; lia|].
        exact (proj2 (ih i ltac:(lia) ok)).
    + destruct (Nat.eq_dec i j) as [eq|ne]; [subst i; split; auto|].
      specialize (ih i ltac:(lia) ok). destruct ih as [G _]. congruence.
  - apply ih; [|exact ok]. destruct (Nat.eq_dec i j); [congruence|lia].
Qed.

Lemma selection (h : nat) (w : History) (m : marked h w) :
  select h w h<h /\ edge h w (select h w h)=true.
Proof.
  destruct (edge_exists h w m) as [i [hi ok]].
  split; [apply range_select; lia|exact (proj1 (best h w h i hi ok))].
Qed.

Lemma rotated_mark (h s : nat) (w u : History) (m : marked h w) (hs : s<h)
    (lit : w s=true) (turn : rotated h w s u) : marked h u.
Proof.
  destruct m as [hh [_ [i [hi dark]]]]. split; [exact hh|]. split.
  - rewrite turn by lia. rewrite Nat.add_0_r, Nat.mod_small by lia. exact lit.
  - destruct (reach h s i hs hi) as [j [hj eq]]. exists j. split; [lia|].
    rewrite turn by lia. now rewrite eq.
Qed.

Lemma rotated_edge (h s : nat) (w u : History) (hs : s<h)
    (turn : rotated h w s u) (i : nat) :
    edge h u i = edge h w ((s+i) mod h).
Proof.
  unfold edge. rewrite !turn by (apply bound; lia).
  rewrite !Nat.Div0.add_mod_idemp_r, Nat.Div0.mod_mod, Nat.Div0.add_mod_idemp_l.
  now rewrite Nat.add_assoc.
Qed.

Lemma rotated_view (h s : nat) (w u : History) (hs : s<h)
    (turn : rotated h w s u) (i : nat) :
    forall j, view h u i j = view h w ((s+i) mod h) j.
Proof.
  induction j; [reflexivity|].
  cbn [view]. rewrite IHj, turn by (apply bound; lia).
  now rewrite Nat.Div0.add_mod_idemp_r, Nat.Div0.add_mod_idemp_l, Nat.add_assoc.
Qed.

Lemma construct (h : nat) (v : seen h) : reader h.
Proof.
  exists (fun w => select h w h).
  intros w m. destruct (selection h w m) as [a e].
  split; [exact a|]. split; [exact e|].
  intros s hs lit u turn.
  pose proof (rotated_mark h s w u m hs lit turn) as mu.
  destruct (selection h u mu) as [b f].
  apply (unique_view h w m v _ _ (bound (s + select h u h) h ltac:(lia)) a).
  apply Nat.le_antisymm.
  - destruct (reach h s _ hs a) as [j [hj J]].
    assert (F : edge h u j=true) by (rewrite (rotated_edge h s w u hs turn), J; exact e).
    pose proof (proj2 (best h u h j hj F)) as B.
    rewrite !(rotated_view h s w u hs turn), J in B. exact B.
  - rewrite (rotated_edge h s w u hs turn) in f.
    exact (proj2 (best h w h _ (bound (s + select h u h) h ltac:(lia)) f)).
Qed.

Lemma period_of_block (m d i : nat) (hm : 2<=m) (hd : 2<=d) :
    ((d+i) mod (m*d)) mod d = i mod d.
Proof.
  pose proof (Nat.div_mod (d+i) (m*d) ltac:(nia)) as E.
  set (r := (d+i) mod (m*d)) in *.
  assert (K : d+i = r + (m*((d+i)/(m*d)))*d) by nia.
  pose proof (f_equal (fun j => j mod d) K) as M.
  cbn beta in M. rewrite Nat.Div0.mod_add in M.
  rewrite <- M. replace (d+i) with (i+1*d) by lia. apply Nat.Div0.mod_add.
Qed.

Lemma obstruction (h : nat) (F : PaceCut.Factor h) : ~reader h.
Proof.
  unfold PaceCut.Factor, PaceCut.someN, PaceCut.both, PaceCut.leN,
    PaceCut.two, PaceCut.eqN, PaceCut.timesN in F.
  destruct F as [m [d [hm [hd eq]]]]. subst h.
  set (w := fun i => (i mod d =? 0)).
  assert (marked_block : marked (m*d) w).
  { unfold marked, w. split; [nia|]. split.
    - rewrite Nat.mod_small by lia. reflexivity.
    - exists 1. split; [nia|]. rewrite Nat.mod_small by lia. reflexivity. }
  assert (lit : w d = true) by (unfold w; now rewrite Nat.Div0.mod_same).
  assert (turn : rotated (m*d) w d w).
  { intros i hi. unfold w. now rewrite period_of_block. }
  intros [choose rule].
  destruct (rule w marked_block) as [hi [edge_ok coherent]].
  pose proof (coherent d ltac:(nia) lit w turn) as moved.
  pose proof (no_fixed (m*d) d _ ltac:(nia) hi moved). lia.
Qed.

Theorem reader_law : ReaderLaw.
Proof.
  intro h. split; [|exact (construct h)].
  intro R. apply (proj2 (PaceCut.ordinary_law h)). intro F. exact (obstruction h F R).
Qed.

Theorem joint_law : JointLaw.
Proof.
  intros n h. unfold iffP, handoff, both, soon. rewrite room. apply and_iff_compat_l.
  exact (reader_law h).
Qed.

Lemma pace_prime (h : nat) (high : 2<=h) : seen h <-> prime h.
Proof.
  assert (H : seen h <-> ~ PaceCut.Factor h) by exact (PaceCut.ordinary_law h).
  rewrite H.
  unfold PaceCut.Factor, PaceCut.someN, PaceCut.both, PaceCut.leN,
         PaceCut.two, PaceCut.eqN, PaceCut.timesN, prime.
  split.
  - intro N. split; [exact high|].
    intros k hk kh [d E]. apply N. exists k,d. repeat split; nia.
  - intros [_ N] [m [d [hm [hd eq]]]]. apply (N m hm ltac:(nia)).
    exists d. nia.
Qed.

Theorem translate_law : TranslateLaw.
Proof.
  intros n h.
  assert (H : handoff n h <-> n+1<h /\ seen h) by exact (joint_law n h).
  split.
  - intro one. destruct (proj1 H one) as [hi v].
    split; [assumption|exact (proj1 (pace_prime h ltac:(lia)) v)].
  - intros [hi p]. apply H. split; [assumption|].
    exact (proj2 (pace_prime h (proj1 p)) p).
Qed.

Theorem first_law : FirstLaw.
Proof.
  split; [|exact PaceCut.first_law].
  split.
  - apply (proj2 (joint_law 16 19)). split; [unfold soon; lia|exact PaceCut.nineteen_law].
  - intros j H. destruct (proj1 (joint_law 16 j) H) as [later visible].
    exact (proj2 (proj2 PaceCut.first_law) j later visible).
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  pose proof (proj2 (proj2 PaceCut.empty_law)) as v.
  split; [intros [r [f H]];lia|]. split; [exact v|].
  apply (proj2 (joint_law 0 2)). split; [unfold soon;lia|exact v].
Qed.

Lemma test_prime (h : nat) (enough : 2<=h)
    (test : forallb (fun i => negb (h mod i =? 0)) (seq 2 (h-2)) = true) : prime h.
Proof.
  split; [assumption|]. intros i hi ih [d E].
  rewrite forallb_forall in test. specialize (test i ltac:(apply in_seq; lia)).
  rewrite E, Nat.Div0.mod_mul in test. discriminate.
Qed.

Theorem seventeen_law : SeventeenLaw.
Proof.
  pose proof (proj2 (pace_prime 17 ltac:(lia))
    (test_prime 17 ltac:(lia) eq_refl)) as v.
  split; [exact v|]. split; [exact (construct _ v)|].
  intro h. pose proof (proj1 (proj1 (joint_law 16 17) h)) as N. unfold soon in N. lia.
Qed.

Theorem six_law : SixLaw.
Proof.
  split.
  - split; [unfold ready; cbn; repeat split; try lia; exists 2; split; [lia|reflexivity]|].
    split; [reflexivity|].
    intros [d [hd [ne F]]].
    assert (cases : d=1 \/ d=2 \/ d=3 \/ d=4 \/ d=5) by lia.
    destruct cases as [E|[E|[E|[E|E]]]]; subst d;
      first [specialize (F 0 ltac:(lia)); discriminate
            |specialize (F 1 ltac:(lia)); discriminate].
  - split; [unfold ready; cbn; repeat split; try lia; exists 2; split; [lia|reflexivity]|]. split; [intro H; discriminate|].
    exists 3. split; [lia|]. split; [lia|].
    intros i hi.
    assert (cases : i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5) by lia.
    destruct cases as [E|[E|[E|[E|[E|E]]]]]; subst i; reflexivity.
Qed.

Theorem later_law : LaterLaw.
Proof.
  split.
  - apply (proj2 (translate_law 16 23)). split; [unfold soon;lia|].
    exact (test_prime 23 ltac:(lia) eq_refl).
  - intros [_ F]. pose proof (F 19 (proj1 (proj1 first_law))). lia.
Qed.

(* Two constructions. Shift just the first interior mark of a regular
   pattern to position 1. Or repeat the pair of marks 0,1 every m places. *)
Definition shifted (d i : nat) := (i =? 0) || (i =? 1) || ((d <? i) && (i mod d =? 0)).
Definition doubled (m i : nat) := i mod m <=? 1.

Lemma hold (w : History) (l b : nat) (le : l <= b) (off : forall i, l<i -> i<=b -> w i=false) :
    record w b=record w l.
Proof.
  induction b; [replace l with 0 by lia; reflexivity|].
  destruct (Nat.eq_dec l (S b)) as [E|E]; [now subst l|].
  cbn [record]. rewrite off by lia. apply IHb; [lia|].
  intros i A B. apply off; lia.
Qed.

Lemma fire (w : History) (i : nat) (hi : 0<i) (lit : w i=true) :
    record w i=(fst (record w (i-1))+1,i).
Proof.
  destruct i; [lia|]. cbn [record]. rewrite lit. now replace (S i-1) with i by lia.
Qed.

Lemma within_block (i b d : nat) (l : b*d<=i) (u : i < (b+1)*d) :
    i mod d = i - b*d.
Proof.
  replace i with (i-b*d+b*d) at 1 by lia.
  rewrite Nat.Div0.mod_add. apply Nat.mod_small. nia.
Qed.

Lemma shifted_on (d i : nat) :
   shifted d i=true <-> i=0 \/ i=1 \/ (d<i /\ i mod d=0).
Proof.
  unfold shifted. rewrite !orb_true_iff, andb_true_iff, !Nat.eqb_eq, Nat.ltb_lt. tauto.
Qed.

Lemma shifted_off (d i : nat) (hi : 1<i) (hu : i<2*d) : shifted d i=false.
Proof.
  apply not_true_is_false. rewrite shifted_on.
  destruct (le_dec d i); [pose proof (within_block i 1 d ltac:(lia) hu)|]; lia.
Qed.

Lemma between (j d i : nat) (hd : 2<=d) (l : (j+2)*d<i) (u : i<=(j+3)*d-1) :
    shifted d i=false.
Proof.
  apply not_true_is_false. rewrite shifted_on.
  pose proof (within_block i (j+2) d ltac:(lia) ltac:(nia)). nia.
Qed.

Lemma shifted_end (d : nat) (hd : 2<=d) (j : nat) :
    record (shifted d) ((j+2)*d) = (j+2,(j+2)*d).
Proof.
  assert (lit : forall b, shifted d ((b+2)*d)=true).
  { intro b. apply shifted_on. right. right. split; [nia|apply Nat.Div0.mod_mul]. }
  induction j as [|j ih].
  - rewrite (fire _ ((0+2)*d) ltac:(nia) (lit 0)).
    rewrite (hold _ 1 ((0+2)*d-1) ltac:(nia) (fun i l u => shifted_off d i l ltac:(nia))).
    reflexivity.
  - rewrite (fire _ ((S j+2)*d) ltac:(nia) (lit (S j))).
    replace (S j+2) with (j+3) by lia.
    rewrite (hold _ ((j+2)*d) ((j+3)*d-1) ltac:(nia) (fun i => between j d i hd)), ih.
    cbn [fst]. f_equal. lia.
Qed.

Lemma shifted_ready (d k : nat) (hd : 2<=d) :
    ready ((k+3)*d) (shifted d) /\ quiet ((k+3)*d) (shifted d).
Proof.
  unfold ready, quiet.
  rewrite (hold _ ((k+2)*d) ((k+3)*d-1) ltac:(nia) (fun i => between k d i hd)), shifted_end by assumption.
  cbn [fst snd]. repeat split; try reflexivity; try nia.
  exists 2. split; [nia|apply shifted_off; lia].
Qed.

Lemma shifted_free (d k : nat) (hd : 2<=d) : ~ twins ((k+3)*d) (shifted d).
Proof.
  set (h := (k+3)*d).
  assert (hh : 3*d<=h) by (unfold h; nia).
  intros [s [hs [p turn]]].
  pose proof (turn 0 ltac:(lia)) as A. pose proof (turn 1 ltac:(lia)) as B.
  rewrite Nat.add_0_r, Nat.mod_small in A by lia.
  assert (U : shifted d 0=true) by reflexivity.
  assert (V : shifted d 1=true) by reflexivity.
  rewrite U in A. rewrite V in B.
  apply shifted_on in A. apply shifted_on in B.
  destruct (Nat.eq_dec s 1) as [one|one].
  - subst s. rewrite Nat.mod_small in B by lia. lia.
  - assert (E : s mod d=0) by lia.
    assert (Q : (s+1) mod d=1).
    { rewrite Nat.Div0.add_mod, E, Nat.add_0_l, Nat.Div0.mod_mod, Nat.mod_small; lia. }
    assert (high : s+1<h).
    { assert (G : h mod d=0) by (unfold h;apply Nat.Div0.mod_mul).
      destruct (lt_dec (s+1) h); [assumption|].
      replace (s+1) with h in Q by lia. lia. }
    rewrite Nat.mod_small in B by lia. lia.
Qed.

Lemma doubled_tail (m j : nat) (hm : 3<=m) :
    record (doubled m) ((j+1)*m-1) = record (doubled m) (j*m+1).
Proof.
  apply hold; [nia|].
  intros i l u. unfold doubled. apply Nat.leb_gt.
  rewrite (within_block i j m) by nia. lia.
Qed.

Lemma doubled_end (m j : nat) (hm : 3<=m) :
    record (doubled m) (j*m+1) = (2*j+1,j*m+1).
Proof.
  assert (one : forall b, doubled m (b*m+1) = true).
  { intro b. unfold doubled. rewrite Nat.add_comm, Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity. }
  induction j as [|j ih].
  - rewrite (fire _ (0*m+1) ltac:(lia) (one 0)). reflexivity.
  - assert (zero : doubled m ((j+1)*m)=true).
    { unfold doubled. now rewrite Nat.Div0.mod_mul. }
    replace (S j) with (j+1) by lia.
    rewrite (fire _ ((j+1)*m+1) ltac:(nia) (one (j+1))).
    replace ((j+1)*m+1-1) with ((j+1)*m) by lia.
    rewrite (fire _ ((j+1)*m) ltac:(nia) zero), doubled_tail, ih by assumption.
    cbn [fst]. f_equal. lia.
Qed.

Lemma doubled_ready (m k : nat) (hm : 3<=m) :
    ready (m*(k+2)) (doubled m) /\ ~ quiet (m*(k+2)) (doubled m).
Proof.
  unfold ready, quiet.
  replace (m*(k+2)) with ((k+1+1)*m) by nia.
  rewrite doubled_tail, doubled_end by assumption. cbn [fst snd].
  split.
  - repeat split; try nia.
    + unfold doubled. rewrite Nat.mod_small by lia. reflexivity.
    + exists 2. split; [nia|]. unfold doubled. rewrite Nat.mod_small by lia. reflexivity.
  - intro E. nia.
Qed.

Lemma doubled_period (m k : nat) (hm : 3<=m) : twins (m*(k+2)) (doubled m).
Proof.
  exists m. split; [nia|]. split; [lia|]. intros i hi.
  rewrite Nat.mul_comm. unfold doubled. rewrite period_of_block by lia. reflexivity.
Qed.

Lemma four_case (w : History) (R : ready 4 w) : quiet 4 w <-> twins 4 w.
Proof.
  destruct R as [start [lo [_ [_ [space [i [hi dark]]]]]]].
  assert (G : ~ (w 1=true /\ w 2=true /\ w 3=true)).
  { intros [a [b c]]. assert (i=0 \/ i=1 \/ i=2 \/ i=3) by lia.
    destruct H as [E|[E|[E|E]]];subst i;congruence. }
  assert (Q : quiet 4 w <-> w 1=false /\ w 2=true /\ w 3=false).
  { unfold quiet. change (0 < fst (record w 3)) in lo.
    change (fst (record w 3)+1<4) in space.
    change (fst (record w 3)*4 = (fst (record w 3)+1)*snd (record w 3)
       <-> w 1=false /\ w 2=true /\ w 3=false).
    cbn [record] in lo,space |- *.
    destruct (w 1), (w 2), (w 3); simpl in *; intuition (try lia; congruence). }
  rewrite Q. split.
  - intros [a [b c]]. exists 2. split; [lia|]. split; [lia|].
    intros x hx. assert (x=0 \/ x=1 \/ x=2 \/ x=3) by lia.
    destruct H as [E|[E|[E|E]]];subst x;cbn;congruence.
  - intros [d [hd [pd turn]]].
    pose proof (turn 0 ltac:(lia)) as A. pose proof (turn 1 ltac:(lia)) as B.
    pose proof (turn 2 ltac:(lia)) as C. pose proof (turn 3 ltac:(lia)) as D.
    assert (d=1 \/ d=2 \/ d=3) by lia.
    destruct H as [E|[E|E]];subst d;cbn in A,B,C,D;
      destruct (w 1), (w 2), (w 3);intuition congruence.
Qed.

Lemma sizes (h : nat) (b : large h) (f : composite h) :
    exists m d, 3<=m /\ 2<=d /\ h=m*d.
Proof.
  unfold large in b.
  unfold composite, PaceCut.Factor, PaceCut.someN, PaceCut.both, PaceCut.leN,
    PaceCut.two, PaceCut.eqN, PaceCut.timesN in f.
  destruct f as [i [j [l [r e]]]].
  destruct (le_dec 3 i); [exists i,j|exists j,i]; repeat split; nia.
Qed.

Lemma large_factor (h : nat) (f : composite h) (ne : h<>4) : large h.
Proof.
  unfold composite, PaceCut.Factor, PaceCut.someN, PaceCut.both, PaceCut.leN,
    PaceCut.two, PaceCut.eqN, PaceCut.timesN in f.
  destruct f as [i [j [l [r e]]]]. unfold large. nia.
Qed.

Lemma tie_blocks (h : nat) (w : History) (r : ready h w) (q : quiet h w) : composite h.
Proof.
  destruct r as [_ [a [b [c [d _]]]]].
  apply (proj1 (PaceCut.repeat_law h)).
  intro v. apply (v _ _ c (Nat.le_lt_trans _ _ _ b c) a b).
  - unfold PaceCut.ltN, PaceCut.nextN. lia.
  - unfold quiet in q. unfold PaceCut.timesN, PaceCut.nextN. now rewrite Nat.add_1_r in q.
Qed.

Lemma twins_block (h : nat) (w : History) (r : ready h w) (t : twins h w) : composite h.
Proof.
  destruct r as [start [_ [_ [_ [_ dark]]]]].
  destruct t as [d [hd [pd turn]]].
  assert (mark : marked h w) by (unfold marked; split; [lia|auto]).
  apply (proj1 (PaceCut.repeat_law h)).
  intro v. assert (P : period h w d).
  { intro i. specialize (turn (i mod h) (bound i h ltac:(lia))).
    rewrite Nat.Div0.add_mod_idemp_r, Nat.add_comm in turn. exact turn. }
  pose proof (rigid h w mark v d hd P). lia.
Qed.

Theorem clock_only_law : ClockOnlyLaw.
Proof.
  intro h. split.
  - intros [w [a [q n]]]. pose proof (tie_blocks _ _ a q) as f.
    split; [apply (large_factor _ f)|exact f]. intro E. subst h.
    exact (n (proj1 (four_case w a) q)).
  - intros [b f]. destruct (sizes h b f) as [m [d [hm [hd E]]]].
    replace h with ((m-3+3)*d) by nia. exists (shifted d).
    exact (conj (proj1 (shifted_ready d (m-3) hd))
      (conj (proj2 (shifted_ready d (m-3) hd)) (shifted_free d (m-3) hd))).
Qed.

Theorem ring_only_law : RingOnlyLaw.
Proof.
  intro h. split.
  - intros [w [a [n t]]]. pose proof (twins_block _ _ a t) as f.
    split; [apply (large_factor _ f)|exact f]. intro E. subst h.
    exact (n (proj2 (four_case w a) t)).
  - intros [b f]. destruct (sizes h b f) as [m [d [hm [hd E]]]].
    replace h with (m*(d-2+2)) by nia. exists (doubled m).
    exact (conj (proj1 (doubled_ready m (d-2) hm))
      (conj (proj2 (doubled_ready m (d-2) hm)) (doubled_period m (d-2) hm))).
Qed.

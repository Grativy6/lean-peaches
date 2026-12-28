From Stdlib Require Import Reals Psatz Lia Arith Bool.
Require TwoReaders AfterTheVote PaceCut.
Open Scope R_scope.

Definition Rates := AfterTheVote.Rates.
Definition capacity (t : nat) := (2^t+1)%nat.
Definition legal := AfterTheVote.legal.
Definition onGrid (w : Rates) (N j D : nat) := exists a, INR D*w N j = INR a.
Definition counted (w : Rates) (N D : nat) :=
  (0<D)%nat /\ forall r, (r<=N)%nat -> onGrid w N r D.
Definition present (w : Rates) (t D : nat) :=
  legal w /\ counted w (S t) D /\ 0<w (S t) O /\ 0<w (S t) (S t).
Definition candidate (n : nat) (w : Rates) (t D : nat) :=
  TwoReaders.handoff n (S t) /\ present w t D.
Definition best (n : nat) (w : Rates) (t D : nat) :=
  candidate n w t D /\ forall v s E, candidate n v s E -> (D<=E)%nat.
Definition stops (w : Rates) (H : nat) :=
  (0<H)%nat /\ 0<w H H /\ forall j, (H<=j)%nat -> w (S j) (S j)=0.
Definition earliest := TwoReaders.earliest.
Definition paceFirst := PaceCut.First.
Definition safe := AfterTheVote.Always.
Definition tomorrow := AfterTheVote.Next.
Definition allW (p : Rates -> Prop) := forall w, p w.
Definition someW (p : Rates -> Prop) := exists w, p w.
Definition allN (p : nat -> Prop) := forall i, p i.
Definition allR (p : R -> Prop) := forall x, p x.
Definition both (p q : Prop) := p /\ q.
Definition iffP (p q : Prop) := p <-> q.
Definition given (p q : Prop) := p -> q.
Definition deny (p : Prop) := ~p.
Definition eqN (i j : nat) := i=j.
Definition leN (i j : nat) := (i<=j)%nat.
Definition step (n : nat) := S n.
Definition leR (a b : R) := a<=b.
Definition zero := 0.
Definition oneCase (D : nat) := 1/INR D.
Definition quietAt (w : Rates) (N : nat) := w N O.
Definition snapshot (w : Rates) (D : nat) :=
  forall j, (j<=16)%nat -> INR D*w 16%nat j = if Nat.eqb j 0 then 5 else 4.
Definition wholeNext (w : Rates) (N D k : nat) :=
  exists v, AfterTheVote.past w v N /\ counted v (S N) D /\ INR D*v (S N) O = INR k.
Definition room (t N : nat) := (2^(t-N)+1)%nat.
Definition singleRow (w : Rates) (N j D : nat) :=
  INR D * AfterTheVote.size j * w N j = 1.
Definition stock (w : Rates) (N D p : nat) :=
  forall j, (j<=N)%nat -> INR (2^p) <= INR D*w N j.
Definition canChange (w : Rates) (N D p : nat) :=
  exists v, AfterTheVote.past w v N /\ counted v (S (N+p)) D /\
    0 < v (S (N+p)) (S (N+p)).
Definition follows (w v : Rates) (N D k : nat) :=
  AfterTheVote.past w v N /\ counted v (S N) D /\ INR D*v (S N) O = INR k.
Definition fits (t N k p : nat) := (2^p+1 <= k /\ k+2^p <= room t N)%nat.

Definition SharpLaw : Prop :=
  allN (fun t => both
    (someW (fun w => present w t (capacity t)))
    (allW (fun w => allN (fun D => given (present w t D) (leN (capacity t) D)))))
.

Definition OptimumLaw : Prop :=
  allN (fun n => allW (fun w => allN (fun t => allN (fun D =>
    iffP (best n w t D) (both (earliest n (step t))
      (both (present w t D) (eqN D (capacity t))))))))
.

Definition PaceLaw : Prop :=
  allN (fun n => allN (fun h =>
    iffP (earliest n h) (paceFirst (step n) h)))
.

Definition DirectLaw : Prop :=
  both (someW (fun w => best 16 w 18 (capacity 18)))
    (allW (fun w => allN (fun t => allN (fun D =>
      given (best 16 w t D) (both (eqN (step t) 19)
        (both (eqN D (capacity 18)) (both (stops w 19) (snapshot w D))))))))
.

Definition StopLaw : Prop :=
  allN (fun n => allW (fun w => allN (fun t => allN (fun D =>
    given (best n w t D) (stops w (step t))))))
.

Definition StartLaw : Prop :=
  allW (fun w => given (legal w) (allR (fun x =>
    iffP (safe w 0 x) (leR x zero))))
.

Definition FloorLaw : Prop :=
  allN (fun n => allW (fun w => allN (fun t => allN (fun D =>
    given (best n w t D) (allN (fun N => given (leN 1 N) (allR (fun x =>
      iffP (safe w N x) (leR x (oneCase D))))))))))
.

Definition RangeLaw : Prop :=
  allN (fun n => allW (fun w => allN (fun t => allN (fun D =>
    given (best n w t D) (allN (fun N => given (leN 1 N) (allR (fun y =>
      iffP (tomorrow w N y) (both (leR (oneCase D) y) (leR y (quietAt w N)))))))))))
.

Definition GridLaw : Prop :=
  allW (fun w => given (legal w) (allN (fun N => allN (fun D =>
    given (counted w N D) (allN (fun j => given (leN j (step N))
      (iffP (counted w (step N) D) (onGrid w (step N) j D))))))))
.

Definition WholeLaw : Prop :=
  allN (fun n => allW (fun w => allN (fun t => allN (fun D =>
    given (best n w t D) (allN (fun N => given (both (leN 1 N) (leN N t))
      (allN (fun k => iffP (wholeNext w N D k)
        (both (leN 1 k) (leN k (room t N)))))))))))
.

Definition FiveLaw : Prop :=
  allW (fun w => given (best 16 w 18 (capacity 18)) (allN (fun k =>
    iffP (wholeNext w 16 (capacity 18) k) (both (leN 1 k) (leN k 5)))))
.

Definition DriftLaw : Prop :=
  someW (fun w => both (legal w) (both (deny (counted w 1 3))
    (both (allN (fun j => given (leN j 2) (singleRow w 2 j 3)))
      (both (onGrid w 2 0 3) (deny (counted w 2 3))))))
.

Definition RowLaw : Prop :=
  someW (fun w => both (legal w) (both (counted w 1 2)
    (both (singleRow w 2 2 2) (deny (counted w 2 2)))))
.

Definition ReachLaw : Prop :=
  allW (fun w => given (legal w) (allN (fun N => allN (fun D =>
    given (counted w N D) (allN (fun p =>
      iffP (canChange w N D p) (stock w N D p)))))))
.

Definition BranchLaw : Prop :=
  allN (fun n => allW (fun w => allN (fun t => allN (fun D =>
    given (best n w t D) (allN (fun N => given (both (leN 1 N) (leN N t))
      (allW (fun v => allN (fun k => given (follows w v N D k)
        (allN (fun p => iffP (canChange v (step N) D p) (fits t N k p))))))))))))
.

Definition MiddleLaw : Prop :=
  allW (fun w => given (best 16 w 18 (capacity 18))
    (allW (fun v => allN (fun k => given (follows w v 16 (capacity 18) k)
      (iffP (canChange v 17 (capacity 18) 1) (eqN k 3))))))
.

Lemma cap_real (t : nat) : INR (capacity t) = 2^t+1.
Proof.
  unfold capacity. rewrite plus_INR, pow_INR. reflexivity.
Qed.

Lemma cap_pos (t : nat) : 0 < INR (capacity t).
Proof.
  rewrite cap_real. pose proof (pow_lt 2 t ltac:(lra)). lra.
Qed.

Lemma cap_mono (i j : nat) : (capacity i <= capacity j)%nat <-> (i<=j)%nat.
Proof.
  unfold capacity. split.
  - intro H. destruct (le_dec i j); [assumption|].
    pose proof (Nat.pow_lt_mono_r 2 j i ltac:(lia) ltac:(lia)). lia.
  - intro H. pose proof (Nat.pow_le_mono_r 2 i j ltac:(lia) H). lia.
Qed.

Lemma units_pos w N D j (u : counted w N D) (hj : (j<=N)%nat) (v : 0<w N j) :
  1<=INR D*w N j.
Proof.
  destruct u as [d grid]. destruct (grid j hj) as [a E].
  assert (pd : 0<INR D) by exact (lt_INR 0 D d).
  pose proof (Rmult_lt_0_compat _ _ pd v). rewrite E in *.
  destruct a; [cbn in *; lra|]. apply (le_INR 1). lia.
Qed.

Lemma pieces w h (l : legal w) (r : nat) (rh : (r<=h)%nat) :
    0 <= AfterTheVote.size r * w h r.
Proof.
  apply Rmult_le_pos.
  - destruct r; [cbn; lra|]. left. apply pow_lt. lra.
  - exact (proj1 (proj2 l) h r rh).
Qed.

Lemma old_mass w h (law : legal w) (n : nat) (nh : (n<=h)%nat) :
    w h O <= AfterTheVote.heldMass w n h.
Proof.
  unfold AfterTheVote.heldMass. induction n as [|n ih].
  - cbn [AfterTheVote.sumTo AfterTheVote.size]. lra.
  - cbn [AfterTheVote.sumTo]. specialize (ih ltac:(lia)).
    pose proof (pieces w h law (S n) nh). lra.
Qed.

Lemma mature_mass w t (l : legal w) :
  AfterTheVote.heldMass w t (S t) + 2^t*w (S t) (S t) = 1.
Proof.
  exact (AfterTheVote.all_mass w l (S t)).
Qed.

Lemma pay w t D (p : present w t D) :
  1 <= INR D * w (S t) O /\
  INR D * w (S t) O <= INR D * AfterTheVote.heldMass w t (S t) /\
  INR D * AfterTheVote.heldMass w t (S t) + 2^t <= INR D.
Proof.
  destruct p as [l [g [q active]]].
  split; [apply units_pos;[exact g|lia|exact q]|]. split.
  - apply Rmult_le_compat_l; [apply pos_INR|]. apply old_mass; [exact l|lia].
  - pose proof (units_pos _ _ _ _ g (Nat.le_refl _) active) as price.
    pose proof (Rmult_le_compat_l (2^t) _ _ (Rlt_le _ _ (pow_lt 2 t ltac:(lra))) price).
    pose proof (f_equal (fun y => INR D*y) (mature_mass w t l)) as E.
    cbn beta in E. lra.
Qed.

Lemma minimum w t D (p : present w t D) : (capacity t <= D)%nat.
Proof.
  apply INR_le. rewrite cap_real. destruct (pay w t D p) as [a [b c]]. lra.
Qed.

(* A single extra quiet case. Before t+1 the ordinary units are split
   equally. At t+1 every ordinary history changes. Later, nothing does. *)
Definition counts (t n j : nat) : R :=
  if Nat.leb n t then 2^(t-n) + (if Nat.eqb j 0 then 1 else 0)
  else if Nat.eqb j 0 || Nat.eqb j (S t) then 1 else 0.
Definition model (t : nat) : Rates := fun n j => counts t n j / INR (capacity t).

Lemma counts_step t n j (jn : (j<=n)%nat) :
  counts t n j = counts t (S n) j + counts t (S n) (S n).
Proof.
  unfold counts.
  destruct (Nat.leb_spec0 n t) as [l|l], (Nat.leb_spec0 (S n) t) as [hi|hi].
  - replace (t-n)%nat with (S (t-S n)) by lia.
    cbn [pow Nat.eqb]. ring.
  - replace n with t in * by lia.
    rewrite Nat.sub_diag, Nat.eqb_refl.
    rewrite (proj2 (Nat.eqb_neq j (S t)) ltac:(lia)), Bool.orb_false_r.
    destruct (j =? 0)%nat; cbn; ring.
  - lia.
  - rewrite (proj2 (Nat.eqb_neq (S n) (S t)) ltac:(lia)).
    cbn [Nat.eqb orb]. ring.
Qed.

Lemma model_law t : legal (model t).
Proof.
  unfold legal, AfterTheVote.legal, model.
  split.
  - unfold counts. cbn [Nat.leb Nat.eqb]. rewrite Nat.sub_0_r.
    replace (2^t+1) with (INR (capacity t)) by apply cap_real.
    field. pose proof (cap_pos t). lra.
  - split.
    + intros n j jn. unfold Rdiv.
      apply Rmult_le_pos; [|left;apply Rinv_0_lt_compat;apply cap_pos].
      unfold counts. pose proof (pow_lt 2 (t-n) ltac:(lra)).
      destruct (n <=? t)%nat, (j =? 0)%nat, (j =? S t)%nat; cbn [orb]; lra.
    + intros n j jn. rewrite (counts_step t n j jn). unfold Rdiv. ring.
Qed.

Lemma model_price t n j : INR (capacity t) * model t n j=counts t n j.
Proof.
  unfold model. field. pose proof (cap_pos t). lra.
Qed.

Lemma model_final t j :
  counts t (S t) j=if (j =? 0)%nat || (j =? S t)%nat then 1 else 0.
Proof.
  unfold counts. rewrite (proj2 (Nat.leb_gt (S t) t) ltac:(lia)). reflexivity.
Qed.

Lemma built t : present (model t) t (capacity t).
Proof.
  split; [apply model_law|]. split.
  - split; [unfold capacity; lia|].
    intros j hj. unfold onGrid. rewrite model_price,model_final.
    destruct (_ || _)%bool; [exists 1%nat|exists 0%nat];reflexivity.
  - split; unfold model; rewrite model_final.
    + apply Rdiv_lt_0_compat; [cbn; lra|apply cap_pos].
    + rewrite Nat.eqb_refl, Bool.orb_true_r. apply Rdiv_lt_0_compat; [lra|apply cap_pos].
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  intro t. split; [exists (model t); apply built|].
  intros w D p. exact (minimum _ _ _ p).
Qed.

Theorem optimum_law : OptimumLaw.
Proof.
  intros n w t D. split.
  - intros [[job p] optimal].
    assert (exactD : D=capacity t).
    { apply Nat.le_antisymm; [|exact (minimum _ _ _ p)].
      apply (optimal (model t) t (capacity t)). exact (conj job (built t)). }
    split; [|exact (conj p exactD)].
    split; [exact job|].
    intros h ok. destruct h as [|s].
    + destruct ok as [[size _] _]. lia.
    + pose proof (optimal (model s) s (capacity s) (conj ok (built s))) as E.
      rewrite exactD in E. apply (proj1 (cap_mono t s)) in E. unfold step. lia.
  - intros [[job first] [p exactD]]. split; [exact (conj job p)|].
    intros v s E [work q]. unfold eqN in exactD. rewrite exactD.
    eapply Nat.le_trans; [apply (proj2 (cap_mono t s))|exact (minimum _ _ _ q)].
    specialize (first _ work). unfold step in first. lia.
Qed.

Theorem pace_law : PaceLaw.
Proof.
  intros n h. unfold paceFirst, step. rewrite <- (Nat.add_1_r n). split.
  - intros [ok minimal]. destruct (proj1 (TwoReaders.joint_law n h) ok) as [later v].
    split; [exact later|]. split; [exact v|].
    intros j L V. apply minimal. exact (proj2 (TwoReaders.joint_law n j) (conj L V)).
  - intros [later [v first]]. split.
    + exact (proj2 (TwoReaders.joint_law n h) (conj later v)).
    + intros j W. destruct (proj1 (TwoReaders.joint_law n j) W) as [L V].
      exact (first j L V).
Qed.

(* Tightness first, then use the empty old row to stop all later moves. *)
Lemma tight w t (p : present w t (capacity t)) :
  INR (capacity t) * w (S t) O = 1 /\
  AfterTheVote.heldMass w t (S t) = w (S t) O /\
  INR (capacity t) * w (S t) (S t) = 1.
Proof.
  destruct (pay _ _ _ p) as [A [B C]].
  pose proof (cap_real t) as E. pose proof (cap_pos t) as P.
  assert (I : INR (capacity t)*w (S t) O=1) by lra.
  assert (J : INR (capacity t)*AfterTheVote.heldMass w t (S t)=1) by lra.
  split; [exact I|]. split.
  - apply (Rmult_eq_reg_l (INR (capacity t))); lra.
  - pose proof (f_equal (fun y => INR (capacity t)*y) (mature_mass w t (proj1 p))) as M.
    cbn beta in M.
    apply (Rmult_eq_reg_l (2^t)); [lra|pose proof (pow_lt 2 t ltac:(lra));lra].
Qed.

Lemma no_middle w h (law : legal w) n (hn : (n<=h)%nat)
  (E : AfterTheVote.heldMass w n h = w h O) :
  forall j, (0<j<=n)%nat -> w h j = 0.
Proof.
  induction n as [|n ih]; intros j hj; [lia|].
  assert (M : AfterTheVote.heldMass w n h + AfterTheVote.size (S n)*w h (S n)=w h O)
    by exact E.
  pose proof (old_mass w h law n ltac:(lia)).
  pose proof (pieces w h law (S n) hn) as piece.
  destruct (Nat.eq_dec j (S n)) as [eq|ne].
  - subst j. cbn [AfterTheVote.size] in M,piece.
    apply (Rmult_eq_reg_l (2^n)); [lra|pose proof (pow_lt 2 n ltac:(lra));lra].
  - apply ih; [lia|lra|lia].
Qed.

Lemma history w v (lw : legal w) (lv : legal v) n h (nh : (n<=h)%nat) :
  (forall i, (i<=h)%nat -> w h i = v h i) ->
  forall i, (i<=n)%nat -> w n i = v n i.
Proof.
  induction nh as [|h nh ih]; [auto|].
  intros E. apply ih. intros j hj.
  rewrite (proj2 (proj2 lw) h j hj), (proj2 (proj2 lv) h j hj).
  rewrite (E j ltac:(lia)), (E (S h) ltac:(lia)). reflexivity.
Qed.

Lemma copies w t (p : present w t (capacity t)) N (nt : (N<=t)%nat) j (l : (j<=N)%nat) :
    INR (capacity t)*w N j = 2^(t-N) + (if Nat.eqb j 0 then 1 else 0).
Proof.
  destruct (tight _ _ p) as [A [B C]].
  assert (E : forall i, (i<=S t)%nat -> w (S t) i = model t (S t) i).
  { intros i hi. apply (Rmult_eq_reg_l (INR (capacity t))); [|pose proof (cap_pos t); lra].
    rewrite model_price, model_final.
    destruct (Nat.eqb_spec i 0) as [q|q]; [subst i;exact A|].
    destruct (Nat.eqb_spec i (S t)) as [f|f]; [subst i;exact C|].
    rewrite (no_middle w (S t) (proj1 p) t ltac:(lia) B i ltac:(lia)). cbn [orb]. ring. }
  rewrite (history w (model t) (proj1 p) (model_law t) N (S t) ltac:(lia) E j l).
  rewrite model_price. unfold counts. now rewrite (proj2 (Nat.leb_le _ _) nt).
Qed.

Lemma permanent w t (p : present w t (capacity t)) (pos : (0<t)%nat) H (later : (S t<=H)%nat) :
  w H O = oneCase (capacity t).
Proof.
  destruct (tight _ _ p) as [A [B C]].
  pose proof (no_middle w (S t) (proj1 p) t ltac:(lia) B 1%nat ltac:(lia)) as empty.
  destruct (AfterTheVote.drop _ (proj1 p) _ _ later) as [d [pay move]].
  pose proof (move 1%nat ltac:(lia)).
  pose proof (proj1 (proj2 (proj1 p)) H 1%nat ltac:(lia)).
  assert (z : d=0) by lra.
  rewrite (move O ltac:(lia)). unfold oneCase.
  apply (Rmult_eq_reg_l (INR (capacity t))); [|pose proof (cap_pos t); lra].
  rewrite Rmult_div_assoc, Rmult_div_r by (pose proof (cap_pos t);lra).
  rewrite z. lra.
Qed.

Lemma room_before n w t D (opt : best n w t D) : (0<t)%nat.
Proof.
  destruct opt as [[[cover elect] _] _].
  apply (proj1 (TwoReaders.room _ _)) in cover. lia.
Qed.

Theorem stop_law : StopLaw.
Proof.
  intros n w t D o.
  pose proof (room_before _ _ _ _ o) as pos.
  destruct (proj1 (optimum_law n w t D) o) as [_ [p E]].
  unfold eqN in E. subst D. unfold stops, step.
  split; [lia|]. split; [exact (proj2 (proj2 (proj2 p)))|].
  intros j late.
  pose proof (proj2 (proj2 (proj1 p)) j O ltac:(lia)) as M.
  rewrite (permanent w t p pos j late), (permanent w t p pos (S j) ltac:(lia)) in M.
  lra.
Qed.

Theorem direct_law : DirectLaw.
Proof.
  pose proof (proj1 TwoReaders.first_law) as first.
  split.
  - exists (model 18). apply (proj2 (optimum_law _ _ _ _)).
    exact (conj first (conj (built 18) eq_refl)).
  - intros w t D o.
    destruct (proj1 (optimum_law _ _ _ _) o) as [[works low] [p E]].
    pose proof (low 19%nat (proj1 first)) as a.
    pose proof (proj2 first _ works) as b.
    unfold step in a,b. assert (T : t=18%nat) by lia.
    subst t. unfold eqN in E. subst D.
    split; [reflexivity|]. split; [reflexivity|]. split.
    + exact (stop_law _ _ _ _ o).
    + intros j hj. rewrite (copies w 18 p 16%nat ltac:(lia) j hj).
      replace (18-16)%nat with 2%nat by reflexivity. destruct (j =? 0)%nat;cbn [pow];ring.
Qed.

Theorem start_law : StartLaw.
Proof.
  intros w l x. split.
  - intro bounded. destruct (proj1 (AfterTheVote.quiet_law w l O x) bounded)
      as [j [hj e]].
    unfold AfterTheVote.leN in hj. replace j with O in e by lia.
    unfold AfterTheVote.leR, AfterTheVote.plusR, AfterTheVote.zero in e.
    unfold leR,zero. lra.
  - intro b. apply (proj2 (AfterTheVote.quiet_law w l O x)).
    exists O. split; [exact (Nat.le_refl 0)|].
    change (x+w O O <= w O O). unfold leR, zero in b. lra.
Qed.

(* Common withdrawals preserve the difference between rows 0 and 1. *)
Lemma gap w t (p : present w t (capacity t)) (pos : (0<t)%nat) N (hn : (1<=N)%nat) :
    w N O - w N 1%nat = oneCase (capacity t).
Proof.
  destruct (tight _ _ p) as [A [B C]].
  pose proof (no_middle w (S t) (proj1 p) t ltac:(lia) B 1%nat ltac:(lia)) as empty.
  pose proof (permanent w t p pos (S t) (Nat.le_refl _)).
  destruct (AfterTheVote.drop w (proj1 p) 1%nat _ hn) as [d [_ q]].
  destruct (AfterTheVote.drop w (proj1 p) 1%nat (S t) ltac:(lia)) as [d' [_ q']].
  rewrite (q O ltac:(lia)), (q 1%nat ltac:(lia)).
  specialize (q' 1%nat ltac:(lia)) as P. specialize (q' O ltac:(lia)). lra.
Qed.

Theorem floor_law : FloorLaw.
Proof.
  intros n w t D o N hn x.
  pose proof (room_before _ _ _ _ o) as pos.
  destruct (proj1 (optimum_law n w t D) o) as [_ [p E]].
  unfold eqN in E. subst D. unfold leN in hn.
  split.
  - intro H.
    assert (agree : AfterTheVote.past w w N).
    { split; [exact (proj1 p)|]. intros; reflexivity. }
    pose proof (H w agree (Nat.max N (S t)) (Nat.le_max_l _ _)) as B.
    change (x <= w (Nat.max N (S t)) O) in B.
    now rewrite (permanent w t p pos _ (Nat.le_max_r _ _)) in B.
  - intro b.
    apply (proj2 (AfterTheVote.quiet_law w (proj1 p) N x)).
    exists 1%nat. split; [exact hn|]. change (x+w N 1%nat <= w N O).
    pose proof (gap w t p pos _ hn). unfold leR in b. lra.
Qed.

Theorem range_law : RangeLaw.
Proof.
  intros n w t D o N hn y.
  pose proof (proj1 (proj2 (proj1 o))) as law.
  assert (F : forall x, safe w N x <-> x<=oneCase D)
    by (intro x; exact (floor_law n w t D o N hn x)).
  assert (R : tomorrow w N y <-> y<=w N O /\
      forall j, (j<=N)%nat -> w N O-y <= w N j)
    by exact (AfterTheVote.range_law w law N y).
  split.
  - intro tmr. split; [|exact (proj1 (proj1 R tmr))].
    destruct tmr as [v [agree eq]].
    pose proof (proj2 (F _) (Rle_refl (oneCase D)) v agree (S N) (Nat.le_succ_diag_r N)) as G.
    change (v (S N) O=y) in eq. rewrite <- eq. exact G.
  - intros [low high]. apply R. split; [exact high|].
    intros j hj.
    assert (g : safe w N (w N O-w N j)).
    { apply (proj2 (AfterTheVote.quiet_law w law N _)).
      exists j. split; [exact hj|]. change (w N O - w N j + w N j <= w N O). lra. }
    pose proof (proj1 (F _) g). unfold leR in low. lra.
Qed.

Lemma recover (D : nat) (x y z : R) (s : z=x+y) (p : 0<=y)
    (old : exists a, INR D*z=INR a) (known : exists b, INR D*x=INR b) :
    exists c, INR D*y=INR c.
Proof.
  destruct old as [a A]. destruct known as [b B].
  rewrite s, Rmult_plus_distr_l, B in A.
  pose proof (Rmult_le_pos _ _ (pos_INR D) p).
  assert (le : (b<=a)%nat) by (apply INR_le; lra).
  exists (a-b)%nat. rewrite minus_INR by assumption. lra.
Qed.

Theorem grid_law : GridLaw.
Proof.
  intros w law N D [dp old] j hj. unfold leN,step in hj. unfold step.
  destruct law as [_ [nonneg pay]].
  split; [intros [_ q];apply q; exact hj|]. intro one.
  assert (amount : onGrid w (S N) (S N) D).
  { destruct (Nat.eq_dec j (S N)) as [eq|ne]; [now subst j|].
    exact (recover D _ _ _ (pay N j ltac:(lia)) (nonneg _ _ (Nat.le_refl _))
      (old j ltac:(lia)) one). }
  split; [exact dp|]. intros r hr.
  destruct (Nat.eq_dec r (S N)) as [eq|ne]; [now subst r|].
  pose proof (pay N r ltac:(lia)) as P. rewrite Rplus_comm in P.
  exact (recover D _ _ _ P (nonneg _ _ hr) (old r ltac:(lia)) amount).
Qed.

Lemma grid_before w t (p : present w t (capacity t)) N (nt : (N<=t)%nat) :
    counted w N (capacity t).
Proof.
  split; [exact (proj1 (proj1 (proj2 p)))|].
  intros j l. unfold onGrid. rewrite (copies _ _ p _ nt _ l).
  exists (2^(t-N) + if Nat.eqb j 0 then 1 else 0)%nat.
  rewrite plus_INR, pow_INR. destruct (Nat.eqb j 0); reflexivity.
Qed.

Theorem whole_law : WholeLaw.
Proof.
  intros n w t D o N [hn nt] k. unfold leN in hn,nt.
  destruct (proj1 (optimum_law _ _ _ _) o) as [_ [p E]].
  unfold eqN in E. subst D.
  pose proof (grid_before _ _ p _ nt) as grid.
  pose proof (cap_pos t) as dp.
  set (D:=capacity t) in *.
  assert (P : INR D * oneCase D=1).
  { unfold oneCase. rewrite Rmult_div_assoc, Rmult_div_r by lra. reflexivity. }
  assert (Q : INR D * w N O = INR (room t N)).
  { unfold D. rewrite (copies _ _ p _ nt O ltac:(lia)).
    unfold room. rewrite plus_INR, pow_INR. reflexivity. }
  assert (R : forall y, tomorrow w N y <-> oneCase D <= y /\ y <= w N O)
    by (intro y; exact (range_law _ _ _ _ o N hn y)).
  split.
  - intros [v [agree [_ y]]].
    assert (V : tomorrow w N (v (S N) O)) by (exists v;exact (conj agree eq_refl)).
    destruct (proj1 (R _) V) as [L U].
    split; apply INR_le.
    + change (1<=INR k). rewrite <- P, <- y. apply Rmult_le_compat_l; lra.
    + rewrite <- Q, <- y. apply Rmult_le_compat_l; lra.
  - intros [lo hi].
    set (y:=INR k / INR D).
    assert (Y : INR D*y = INR k)
      by (unfold y; rewrite Rmult_div_assoc, Rmult_div_r by lra; reflexivity).
    assert (u : tomorrow w N y).
    { apply R. split; apply (Rmult_le_reg_l (INR D)); try lra.
      - rewrite P, Y. exact (le_INR _ _ lo).
      - rewrite Y, Q. exact (le_INR _ _ hi). }
    destruct u as [v [a val]]. change (v (S N) O=y) in val.
    assert (past : counted v N D).
    { split; [exact (proj1 grid)|]. intros j lj. unfold onGrid.
      rewrite (proj2 a N (Nat.le_refl _) j lj). exact (proj2 grid j lj). }
    assert (amount : INR D*v (S N) O = INR k) by now rewrite val.
    exists v. split; [exact a|]. split; [|exact amount].
    apply (proj2 (grid_law v (proj1 a) N D past O (Nat.le_0_l _))).
    now exists k.
Qed.

Theorem five_law : FiveLaw.
Proof.
  intros w opt k. assert (B : both (leN 1 16) (leN 16 18)) by (unfold both,leN;lia).
  exact (whole_law 16%nat w 18%nat (capacity 18) opt 16%nat B k).
Qed.

Definition fair : Rates := fun n j => (1/2)^n.

Lemma fair_legal : legal fair.
Proof.
  split; [reflexivity|]. split.
  - intros n j l. left. unfold fair. apply pow_lt. lra.
  - intros n j l. unfold fair. cbn [pow]. lra.
Qed.

Lemma halves (a : nat) : 2*INR a <> 1 /\ 2*INR a <> 3.
Proof.
  assert (claim : forall b : nat, 2*INR a=INR b -> (2*a=b)%nat).
  { intros b E. apply INR_eq. rewrite mult_INR. exact E. }
  split; intro H.
  - pose proof (claim 1%nat H). lia.
  - assert (Q : INR 3=3) by (cbn;ring). rewrite <- Q in H. pose proof (claim 3%nat H). lia.
Qed.

Theorem drift_law : DriftLaw.
Proof.
  set (w:=AfterTheVote.once fair 1%nat (1/6)).
  assert (law : legal w).
  { apply (proj1 (proj1 (AfterTheVote.extend fair 1 (1/6) fair_legal ltac:(lra)
        ltac:(intros; unfold fair; cbn [pow];lra)))). }
  exists w. split; [exact law|]. split.
  - intros [_ old]. destruct (old O ltac:(lia)) as [a E].
    apply (proj2 (halves a)). rewrite <- E.
    unfold w, AfterTheVote.once, fair. cbn. field.
  - split.
    + intros j hj. unfold leN in hj.
      assert (j=O \/ j=1%nat \/ j=2%nat) by lia.
      destruct H as [E|[E|E]]; subst j; unfold singleRow, w, AfterTheVote.once, fair;
        cbn; field.
    + split.
      * exists 1%nat. unfold w, AfterTheVote.once, fair. cbn. field.
      * intros [_ grid]. destruct (grid 2%nat ltac:(lia)) as [a E].
        apply (proj1 (halves a)). rewrite <- E. unfold w, AfterTheVote.once. cbn. field.
Qed.

Theorem row_law : RowLaw.
Proof.
  exists fair. split; [apply fair_legal|]. split.
  - split; [lia|]. intros j hj. exists 1%nat. change (2*(1/2)^1=1). field.
  - split.
    + change (2 * 2^1 * (1/2)^2 = 1). field.
    + intros [_ grid]. destruct (grid 2%nat ltac:(lia)) as [a E].
      apply (proj1 (halves a)). rewrite <- E. change (2*(2*(1/2)^2)=1). field.
Qed.

(* At the next gap one common payment goes to every changing history.
   The previous table remains observable without reading the future. *)
Lemma earlier_grid w (D H : nat) (l : legal w) (g : counted w H D) N (nh : (N<=H)%nat) :
  counted w N D.
Proof.
  induction nh as [|h nh ih]; [exact g|].
  apply ih. destruct g as [dp old]. split; [exact dp|].
  intros r rh. destruct (old r ltac:(lia)) as [a A].
  destruct (old (S h) (Nat.le_refl _)) as [b B].
  exists (a+b)%nat. rewrite (proj2 (proj2 l) h r rh), Rmult_plus_distr_l, A, B, plus_INR. reflexivity.
Qed.

Lemma take_units w N D (law : legal w) (g : counted w N D) p (s : stock w N D p) :
  exists v, AfterTheVote.past w v N /\ counted v (S N) D /\ INR D*v (S N) (S N)=INR (2^p).
Proof.
  assert (dp : 0 < INR D) by exact (lt_INR 0 _ (proj1 g)).
  set (u:=INR (2^p) / INR D).
  assert (price : INR D*u=INR (2^p)).
  { unfold u. rewrite Rmult_div_assoc, Rmult_div_r by lra. reflexivity. }
  assert (pos : 0<=u).
  { apply (Rmult_le_reg_l _ _ _ dp). rewrite Rmult_0_r, price. apply pos_INR. }
  assert (enough : forall j, (j<=N)%nat -> u<=w N j).
  { intros j hj. apply (Rmult_le_reg_l _ _ _ dp). rewrite price. apply s. exact hj. }
  set (v:=AfterTheVote.once w N u).
  assert (a : AfterTheVote.past w v N) by exact (proj1 (AfterTheVote.extend w N u law pos enough)).
  assert (paid : INR D*v (S N) (S N)=INR (2^p)).
  { unfold v, AfterTheVote.once. rewrite (proj2 (Nat.leb_gt (S N) N) ltac:(lia)), Nat.eqb_refl.
    exact price. }
  assert (prev : counted v N D).
  { split; [exact (proj1 g)|]. intros j hj. unfold onGrid.
    rewrite (proj2 a N (Nat.le_refl _) j hj). exact (proj2 g j hj). }
  exists v. split; [exact a|]. split; [|exact paid].
  apply (proj2 (grid_law v (proj1 a) N D prev (S N) (Nat.le_refl _))).
  now exists (2^p)%nat.
Qed.

Theorem reach_law : ReachLaw.
Proof.
  intros w law N D g p. revert N w law g.
  induction p as [|p ih]; intros N w law g.
  - unfold canChange. rewrite Nat.add_0_r. split.
    + intros [v [a [u active]]] j hj.
      pose proof (units_pos _ _ _ _ u (Nat.le_refl _) active) as paid.
      pose proof (proj1 (proj2 (proj1 a)) (S N) j ltac:(lia)) as nn.
      pose proof (Rmult_le_pos _ _ (pos_INR D) nn).
      change (1<=INR D*w N j).
      rewrite <- (proj2 a N (Nat.le_refl _) j hj), (proj2 (proj2 (proj1 a)) N j hj).
      rewrite Rmult_plus_distr_l. lra.
    + intro s. destruct (take_units w N D law g O s) as [v [a [u y]]].
      exists v. split; [exact a|]. split; [exact u|].
      assert (dp : 0<INR D) by exact (lt_INR 0 _ (proj1 g)).
      apply (Rmult_lt_reg_l (INR D) _ _ dp). rewrite Rmult_0_r, y.
      change (0<1). lra.
  - assert (twice : INR (2^S p)=INR (2^p)+INR (2^p)).
    { replace (2^S p)%nat with (2^p+2^p)%nat by (rewrite Nat.pow_succ_r';lia).
      apply plus_INR. }
    unfold canChange. replace (N+S p)%nat with (S N+p)%nat by lia. split.
    + intros [v [a [u active]]] j hj.
      pose proof (earlier_grid _ _ _ (proj1 a) u (S N) ltac:(lia)) as old.
      assert (past : AfterTheVote.past v v (S N)).
      { split; [exact (proj1 a)|]. intros;reflexivity. }
      assert (s : stock v (S N) D p).
      { apply (proj1 (ih _ _ (proj1 a) old)). exists v. exact (conj past (conj u active)). }
      rewrite twice, <- (proj2 a N (Nat.le_refl _) j hj),
        (proj2 (proj2 (proj1 a)) N j hj), Rmult_plus_distr_l.
      apply Rplus_le_compat; apply s; lia.
    + intro s.
      assert (half : stock w N D p).
      { intros j hj. specialize (s j hj). rewrite twice in s.
        pose proof (pos_INR (2^p)). lra. }
      destruct (take_units w N D law g p half) as [v [a [u y]]].
      assert (rest : stock v (S N) D p).
      { intros j hj. destruct (Nat.eq_dec j (S N)) as [eq|ne].
        - subst j. rewrite y. lra.
        - specialize (s j ltac:(lia)).
          rewrite twice, <- (proj2 a N (Nat.le_refl _) j ltac:(lia)),
             (proj2 (proj2 (proj1 a)) N j ltac:(lia)), Rmult_plus_distr_l, y in s. lra. }
      destruct (proj2 (ih _ _ (proj1 a) u) rest) as [z [b [q h]]].
      exists z. split; [|exact (conj q h)].
      split; [exact (proj1 b)|].
      intros t ht j hj. rewrite (proj2 b t ltac:(lia) j hj), (proj2 a t ht j hj).
      reflexivity.
Qed.

Theorem branch_law : BranchLaw.
Proof.
  intros n w t D o N [pos nt] v k [a [g amount]] p.
  destruct (proj1 (optimum_law _ _ _ _) o) as [_ [pay E]].
  unfold eqN in E. subst D. unfold leN in pos,nt.
  assert (old : forall j, (j<=N)%nat ->
    INR (capacity t)*v (S N) j + INR (capacity t)*v (S N) (S N) =
    2^(t-N)+(if j =? 0 then 1 else 0)).
  { intros j jn. rewrite <- Rmult_plus_distr_l, <- (proj2 (proj2 (proj1 a)) N j jn),
      (proj2 a N (Nat.le_refl _) j jn).
    exact (copies w t pay N nt j jn). }
  pose proof (old O ltac:(lia)) as Q.
  rewrite amount in Q. cbn [Nat.eqb] in Q.
  assert (new_row : INR k + INR (capacity t)*v (S N) (S N) = INR (room t N)).
  { unfold room. rewrite plus_INR, pow_INR. exact Q. }
  assert (kept : forall j, (0<j<=N)%nat -> INR (capacity t)*v (S N) j + 1=INR k).
  { intros j hj. specialize (old j ltac:(lia)).
    rewrite (proj2 (Nat.eqb_neq j 0) ltac:(lia)) in old. lra. }
  assert (reach : canChange v (S N) (capacity t) p <-> stock v (S N) (capacity t) p)
    by exact (reach_law v (proj1 a) _ _ g p).
  unfold iffP,step,fits. rewrite reach. split.
  - intro H.
    pose proof (H 1%nat ltac:(lia)) as L.
    pose proof (H (S N) (Nat.le_refl _)) as U.
    pose proof (kept 1%nat ltac:(lia)).
    split;apply INR_le; rewrite plus_INR; [change (INR (2^p)+1 <= INR k)|];lra.
  - intros [lo hi] j hj.
    apply le_INR in lo,hi. rewrite plus_INR in lo,hi.
    change (INR (2^p)+1 <= INR k) in lo.
    destruct (Nat.eq_dec j (S N)) as [T|T]; [subst j; lra|].
    destruct (Nat.eq_dec j O) as [Z|Z]; [subst j; lra|].
    specialize (kept j ltac:(lia)). lra.
Qed.

Theorem middle_law : MiddleLaw.
Proof.
  intros w o v k a.
  assert (B : both (leN 1 16) (leN 16 18)) by (unfold both,leN;lia).
  pose proof (branch_law 16%nat w 18%nat _ o 16%nat B v k a 1%nat) as H.
  change (canChange v 17%nat (capacity 18) 1%nat <-> (3<=k /\ k+2<=5)%nat) in H.
  unfold iffP,eqN. rewrite H. lia.
Qed.

From Stdlib Require Import Arith List ZArith Lia.
Require PublicCounter ShiftedRow BinaryRows FollowColumns SafeWalk
  OddStop OneLamp StopCode TenTicks RowScale SevenLamps.
Open Scope nat_scope.

Definition allN (p:nat->Prop) := forall n,p n.
Definition someN (p:nat->Prop) := exists n,p n.
Definition allL (p:OneLamp.Lamp->Prop) := forall f,p f.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition given (p q:Prop) := p -> q.
Definition iffP (p q:Prop) := p <-> q.
Definition deny (p:Prop) := ~p.
Definition eqN (a b:nat) := a=b.
Definition leN (a b:nat) := a<=b.
Definition ltN (a b:nat) := a<b.
Definition addN (a b:nat) := a+b.
Definition subN (a b:nat) := a-b.
Definition nextN := S.
Definition pow := PublicCounter.pow.
Definition lengthAt := ShiftedRow.span_at.
Definition catalogue k u d n := In (Z.of_nat n) (BinaryRows.tree k (Z.of_nat u) d).
Definition passes k d n := Nat.divide (pow d) (BinaryRows.count n k).
Definition price := BinaryRows.size.
Definition warns := SafeWalk.hit.
Definition step := BinaryRows.jump.
Definition readout k u (v:Z) := BinaryRows.jumpZ k (Z.of_nat u)=v.
Definition route := BinaryRows.walk.
Definition earlier := FollowColumns.earlier_jump.
Definition finish := OddStop.cap.
Definition band := SafeWalk.budget.
Definition clipped := SafeWalk.bounded.
Definition answer := SafeWalk.answer.
Definition sensitive := OneLamp.sensitive.
Definition exactLight f k b :=
  OneLamp.faithful (OneLamp.signal f k b) (ShiftedRow.span_at k b).
Definition lightWindow f k b t :=
  OneLamp.recovers (OneLamp.signal f k b) (ShiftedRow.span_at k b) t.
Definition spots k b t n m := OneLamp.prefix (OneLamp.signal OneLamp.zeroLamp k b) t n m.
Definition remembered := PublicCounter.agrees.
Definition zeroLamp := OneLamp.zeroLamp.
Definition minN := Nat.min.

Definition valid : nat -> nat -> Prop :=
  fun k u => both (ltN 0 k) (ltN k u)
.

Definition odd : nat -> nat :=
  fun m => nextN (addN m m)
.

Definition found : nat -> nat -> nat -> Prop :=
  fun k u z => someN (fun n => both (leN u n) (both (leN n z) (warns k n)))
.

Definition visits : nat -> nat -> nat -> nat -> Prop :=
  fun k u t n => both (eqN (route k u t) n)
    (allN (fun i => given (ltN i t) (deny (eqN (route k u i) n))))
.

Definition leastHit : nat -> nat -> nat -> Prop :=
  fun k u v => both (leN u v) (both (warns k v)
    (allN (fun n => given (leN u n) (given (warns k n) (leN v n)))))
.

Definition code : nat -> nat -> nat -> nat -> nat :=
  fun k u z t => minN (nextN z) (clipped k u z t)
.

Definition flat : nat -> nat -> nat -> nat -> Prop :=
  fun k u z t => eqN (code k u z t) (code k u z (nextN t))
.

Definition stops : nat -> nat -> nat -> nat -> Prop :=
  fun k u z t => both (flat k u z t)
    (allN (fun i => given (ltN i t) (deny (flat k u z i))))
.

Definition CatalogueLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun d => allN (fun n => given (ltN 0 k) (given (leN k u)
      (iffP (catalogue k u d n)
    (both (leN u n) (both (ltN n (addN u (lengthAt k d))) (passes k d n)))))))))
.

Definition StepLaw : Prop :=
  allN (fun k => allN (fun u => given (valid k u) (both (leN u (step k u))
    (both (ltN (step k u) (addN u (lengthAt k (price u k))))
      (both (passes k (price u k) (step k u))
        (allN (fun n => given (leN u n) (given (passes k (price u k) n) (leN (step k u) n)))))))))
.

Definition SafeLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun n => given (valid k u) (given (leN u n) (given
      (warns k n) (leN (step k u) n))))))
.

Definition FixedLaw : Prop :=
  allN (fun k => allN (fun u => given (valid k u) (iffP (eqN (step k u) u) (warns k u))))
.

Definition LanesLaw : Prop :=
  allN (fun m => allN (fun u => given (ltN (pow m) u) (eqN (step (pow m) u) (earlier m u))))
.

Definition ProgressLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun t => given (valid k u) (both (leN u (route k u t))
    (either (warns k (route k u t)) (leN (addN u t) (route k u t)))))))
.

Definition CompleteLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun z => given (valid k u) (given (leN u z) (iffP (found k u z)
    (leN (route k u (addN (subN z u) 1)) z))))))
.

Definition StopLaw : Prop :=
  allN (fun m => allN (fun u => given (ltN 0 m) (given (ltN (odd m) u) (given (leN (finish m)
      (step (odd m) u)) (allN (fun n => given (leN u n) (deny (warns (odd m) n))))))))
.

Definition MergeLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun v => given (valid k u) (given (leN u v) (both (leN (step k u) (step k v))
    (iffP (eqN (step k v) (step k u)) (both (leN v (step k u)) (passes k (price v k) (step k u)))))))))
.

Definition BetweenLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun v => allN (fun t => given (valid k u) (given (leN u
      v) (given (leN v (step k u)) (both
    (leN (route k u t) (route k v t)) (leN (route k v t) (route k u (nextN t))))))))))
.

Definition ArrivalLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun v => allN (fun t => allN (fun r => allN (fun n =>
      given (valid k u) (given (leN u v) (given (leN v (step k u)) (given (visits k u t n) (given (visits k v r n) (both (leN r t) (leN t (nextN r)))))))))))))
.

Definition GrowthLaw : Prop :=
  allN (fun k => allN (fun u => given (valid k u) (given (deny (warns k (step k u))) (leN
      (addN (price u k) 2) (price (step k u) k)))))
.

Definition SpaceLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun z => allN (fun t => given (valid k u) (given (leN u
      z) (ltN (clipped k u z t) (addN z (lengthAt k (price z k)))))))))
.

Definition BudgetLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun z => given (valid k u) (both (iffP (found k u z) (leN (answer k u z) z))
    (given (leN (answer k u z) z) (leastHit k u (answer k u z)))))))
.

Definition LightLaw : Prop :=
  allN (fun k => allN (fun b => given (ltN 0 k) (allL (fun f =>
    iffP (exactLight f k (nextN b)) (sensitive f b)))))
.

Definition WindowLaw : Prop :=
  allN (fun k => allN (fun b => given (ltN 0 k) (allL (fun f =>
    iffP (lightWindow f k (nextN b) (subN (lengthAt k (nextN b)) 1)) (sensitive f b)))))
.

Definition SharpLaw : Prop :=
  allN (fun b => deny (lightWindow zeroLamp 1 (nextN b) (subN (lengthAt 1 (nextN b)) 2)))
.

Definition ZeroLaw : Prop :=
  allN (fun k => allN (fun b => given (ltN 0 k) (lightWindow zeroLamp k (nextN b) (subN (lengthAt k (nextN b)) 1))))
.

Definition CounterLaw : Prop :=
  allN (fun b => allN (fun n => allN (fun m => iffP (spots 16 (nextN b) (subN (lengthAt 16 (nextN b)) 1) n m)
    (remembered (nextN b) n m))))
.

Definition RouteLaw : Prop :=
  both (both (eqN (step 2 6) 26) (both (eqN (step 2 26) 90) (eqN (step 2 90) 90)))
    (both (both (eqN (step 2 8) 37) (eqN (step 2 37) 90))
      (both (eqN (step 2 11) 90) (both (eqN (step 3 8) 23) (eqN (step 3 23) 23))))
.

Definition LargeLaw : Prop :=
  both (readout 14 30 134217757) (readout 16 34 2881672198)
.

Definition StopOrderLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun v => allN (fun z => allN (fun t =>
    given (valid k u) (given (leN u v) (given (leN v (step k u))
      (both (leN (code k u z t) (code k v z t)) (leN (code k v z t) (code k u z (nextN t)))))))))))
.

Definition StopTimeLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun v => allN (fun z => allN (fun t => allN (fun r =>
    given (valid k u) (given (leN u v) (given (leN v (step k u))
      (given (stops k u z t) (given (stops k v z r) (both (leN r t) (leN t (nextN r)))))))))))))
.

Definition SettledLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun z => given (valid k u) (flat k u z (band k u z)))))
.

Definition OvershootLaw : Prop :=
  both (eqN (clipped 2 6 20 2) 26) (both (eqN (clipped 2 8 20 1) 37)
    (both (eqN (code 2 6 20 2) 21) (eqN (code 2 8 20 1) 21)))
.

Definition TenLaw : Prop :=
  allN (fun t => iffP (lightWindow zeroLamp 2 3 t) (leN 10 t))
.

Theorem ten_law : TenLaw.
Proof. exact TenTicks.shortest. Qed.

Theorem catalogue_law : CatalogueLaw.
Proof.
  intros k u d n P _. unfold iffP,catalogue,both,leN,ltN,lengthAt,passes,pow,addN.
  rewrite (BinaryRows.tree_spec k u d P).
  split.
  - intros (v&E&L&D). apply Nat2Z.inj in E;subst v. apply BinaryRows.raw_nat in D. tauto.
  - intros (L&A&H). exists n. split;[reflexivity|]. apply BinaryRows.raw_nat in H. tauto.
Qed.

Theorem step_law : StepLaw.
Proof.
  intros k u [P _]. destruct (BinaryRows.jump_spec k u P) as [[L R] H].
  exact (conj L (conj R H)).
Qed.

Theorem safe_law : SafeLaw.
Proof. intros k u n [P _]. exact (SafeWalk.no_skip k u n P). Qed.
Theorem fixed_law : FixedLaw.
Proof. intros k u [P L]. exact (SafeWalk.fixed k u P L). Qed.
Theorem lanes_law : LanesLaw.
Proof. intros m u _. exact (FollowColumns.agree m u). Qed.
Theorem progress_law : ProgressLaw.
Proof.
  intros k u t [P L]. split;[exact (SafeWalk.grows k u t P)|exact (SafeWalk.advance k u t P L)].
Qed.

Theorem complete_law : CompleteLaw.
Proof.
  intros k u z [P L] A. unfold iffP. rewrite <- (SafeWalk.complete k u z P L A).
  unfold found,someN,both,leN,warns,SafeWalk.found.
  split;intros (n&H);exists n;tauto.
Qed.

Theorem stop_law : StopLaw.
Proof.
  intros m u P. replace (odd m) with (2*m+1) by (unfold odd,nextN,addN;lia).
  intros _ D. exact (SafeWalk.stop m u P D).
Qed.
Theorem merge_law : MergeLaw.
Proof.
  intros k u v [P _] G. split;[exact (SafeWalk.monotone k u v P G)|exact (SafeWalk.same k u v P G)].
Qed.
Theorem between_law : BetweenLaw.
Proof. intros k u v t [P _] A B. exact (SafeWalk.between k u v t P (conj A B)). Qed.
Theorem arrival_law : ArrivalLaw.
Proof. intros k u v t r n [P _] A B. exact (SafeWalk.arrival k u v n t r P (conj A B)). Qed.
Theorem growth_law : GrowthLaw.
Proof. intros k u [P L]. exact (SafeWalk.two_bits k u P L). Qed.
Theorem space_law : SpaceLaw.
Proof. intros k u z t [P _] A. exact (SafeWalk.limited k u z t P A). Qed.
Theorem budget_law : BudgetLaw.
Proof.
  intros k u z [P L]. destruct (SafeWalk.answer_spec k u z P L) as [A H].
  split;[|exact H]. unfold iffP,leN,answer. rewrite <- A.
  unfold found,someN,both,leN,warns,SafeWalk.found.
  split;intros (n&G);exists n;tauto.
Qed.

Theorem light_law : LightLaw.
Proof. intros k b P f. exact (OneLamp.test_iff k b f P). Qed.
Theorem window_law : WindowLaw.
Proof. intros k b P f. exact (OneLamp.one_short k b f P). Qed.
Theorem sharp_law : SharpLaw.
Proof. exact OneLamp.sharp. Qed.
Theorem zero_law : ZeroLaw.
Proof. intros k b P. exact (proj2 (window_law k b P zeroLamp) (OneLamp.zero_on b)). Qed.
Theorem counter_law : CounterLaw.
Proof.
  intros b n m. pose proof (zero_law 16 b (Nat.lt_0_succ 15) n m) as V.
  exact (iff_trans V (iff_sym (PublicCounter.period_law b n m))).
Qed.

Theorem route_law : RouteLaw.
Proof. repeat split;vm_compute;reflexivity. Qed.

Lemma as_integer k u : 0<k -> k<u -> BinaryRows.jumpZ k (Z.of_nat u)=Z.of_nat (step k u).
Proof. apply SafeWalk.binary_output. Qed.

Theorem large_law : LargeLaw.
Proof. split;vm_compute;reflexivity. Qed.

Theorem stop_order_law : StopOrderLaw.
Proof. intros k u v z t [P _] A B. exact (StopCode.order k u v z t P (conj A B)). Qed.
Theorem stop_time_law : StopTimeLaw.
Proof. intros k u v z t r [P _] A B. exact (StopCode.difference k u v z t r P (conj A B)). Qed.
Theorem settled_law : SettledLaw.
Proof. intros k u z [P L]. exact (StopCode.done k u z P L). Qed.
Theorem overshoot_law : OvershootLaw.
Proof. repeat split;vm_compute;reflexivity. Qed.

From Stdlib Require Import NArith Lia List Bool Arith.
Import ListNotations.
Open Scope N_scope.

Definition Replies := list bool -> bool.
Inductive Tree := tip (answer : bool) | ask (low high : Tree).
Fixpoint height (t : Tree) : nat :=
  match t with tip _ => O | ask a b => S (Nat.max (height a) (height b)) end.
Fixpoint score (f : Replies) (d : nat) : N :=
  match d with
  | O => if f [] then 1 else 0
  | S k => score (fun w => f (false::w)) k + score (fun w => f (true::w)) k
  end.
Fixpoint run (t : Tree) (w : list bool) : bool :=
  match t with
  | tip b => b
  | ask a b => match w with [] => false | false::l => run a l | true::l => run b l end
  end.
Definition grid (d : nat) : N := 2^(N.of_nat d).
Fixpoint yes (t : Tree) (d : nat) : N :=
  match t with
  | tip b => if b then grid d else 0
  | ask a b => match d with O => 0 | S n => yes a n + yes b n end
  end.
Definition paid (free d : nat) := if Nat.eqb free 0 then grid d else 0.
Fixpoint charge (t : Tree) (free d : nat) : N :=
  match t with
  | tip _ => 0
  | ask a b => paid free d + (charge a (Nat.pred free) (Nat.pred d)
                              + charge b (Nat.pred free) (Nat.pred d))
  end.
Fixpoint pathBill (k free d : nat) : N :=
  match k with O => 0 | S j => paid free d + pathBill j (Nat.pred free) (Nat.pred d) end.
Fixpoint strand (l : list bool) : Tree :=
  match l with
  | [] => tip false
  | true::t => ask (tip true) (strand t)
  | false::t => ask (strand t) (tip false)
  end.

Definition choice := strand [false;false;false;false;true;false;false;true;false;false;true;true;false;true;true;true;false;false;true;true;true;true;true].
Definition allTree (p : Tree -> Prop) := forall t, p t.
Definition allReply (p : Replies -> Prop) := forall f, p f.
Definition allD (p : nat -> Prop) := forall d, p d.
Definition allC (p : N -> Prop) := forall k, p k.
Definition given (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition iffP (a b : Prop) := a <-> b.
Definition deny (a : Prop) := ~a.
Definition eqC (a b : N) := a=b.
Definition leC (a b : N) := a<=b.
Definition eqD (a b : nat) := a=b.
Definition leD (a b : nat) := (a<=b)%nat.
Definition price (t : Tree) (d : nat) := charge t 16 d.
Definition tariff (d : nat) := 254 * grid (d-23).
Definition hit (m d : N) :=
  0<d /\ 35999156*d<=1000000000*m /\ 1000000000*m<=35999198*d.
Definition fourCopies (m e : N) := 4*m + e.
Fixpoint active (t : Tree) (j : nat) : N :=
  match t with
  | tip _ => 0
  | ask a b => match j with O => 1 | S n => active a n + active b n end
  end.
Definition oneUntil (j k : nat) := if Nat.ltb j k then 1 else 0.

Fixpoint used (t : Tree) (free : nat) (w : list bool) : N :=
  match t with
  | tip _ => 0
  | ask a b => match w with
      | [] => 0
      | x::l => (if Nat.eqb free 0 then 1 else 0) +
         (if x then used b (Nat.pred free) l else used a (Nat.pred free) l)
      end
  end.
Fixpoint sumCost (f : list bool -> N) (d : nat) : N :=
  match d with
  | O => f []
  | S n => sumCost (fun w => f (false::w)) n + sumCost (fun w => f (true::w)) n
  end.
Definition measured (t : Tree) (free d : nat) := sumCost (used t free) d.

Definition PureLaw : Prop :=
  allReply (fun f => deny (hit (score f 16) (grid 16)))
.

Definition TallyLaw : Prop :=
  allTree (fun t => allD (fun d => eqC (score (run t) d) (yes t d)))
.

Definition DepthLaw : Prop :=
  allD (fun d => allC (fun m => given (hit m (grid d)) (leD 23 d)))
.

Definition FirstLaw : Prop :=
  allC (fun m => iffP (hit m (grid 23)) (eqC m 301983))
.

Definition PriceLaw : Prop :=
  allTree (fun t => allD (fun d => given (leD (height t) d)
    (given (hit (yes t d) (grid d))
      (both (leD 23 (height t)) (leC (tariff d) (price t d))))))
.

Definition ExampleLaw : Prop :=
  both (eqD (height choice) 23)
    (both (eqC (yes choice 23) 301983)
      (both (hit (score (run choice) 23) (grid 23)) (eqC (price choice 23) 254)))
.

Definition MinimumLaw : Prop :=
  both (allC (fun m => allC (fun d => given (hit m d) (leC 4889 d))))
    (allC (fun m => iffP (hit m 4889) (eqC m 176)))
.

Definition NearbyLaw : Prop :=
  allC (fun m => allC (fun d => given (hit m d)
    (both (given (leC d 65536) (leC d 64807))
          (given (leC 65536 d) (leC 66446 d)))))
.

Definition EndpointsLaw : Prop :=
  both (hit 2333 64807) (hit 2392 66446)
.

Definition SpareLaw : Prop :=
  allC (fun m => allC (fun e => given (leC e 1)
    (iffP (hit (fourCopies m e) 262145) (both (eqC m 2359) (eqC e 1)))))
.

Definition SpineLaw : Prop :=
  allTree (fun t => allD (fun d => given (leD (height t) d)
    (given (hit (yes t d) (grid d)) (given (eqC (price t d) (tariff d))
      (allD (fun j => given (leD 16 j) (eqC (active t j) (oneUntil j 23))))))))
.

Definition ReadingLaw : Prop :=
  allTree (fun t => allD (fun f => allD (fun d => given (leD (height t) d)
    (eqC (measured t f d) (charge t f d)))))
.

Definition ReceiptLaw : Prop :=
  eqC (measured choice 16 23) 254
.

Definition QuotaLaw : Prop :=
  allTree (fun t => allD (fun d => given (leD (height t) d)
    (given (hit (yes t d) (grid d)) (given (eqC (price t d) (tariff d))
      (both (eqD (height t) 23) (both (eqC (yes t 16) 2359)
        (eqC (yes t 23) 301983)))))))
.

Lemma full_grid (m : N) : ~hit m (grid 16).
Proof.
  change (~hit m 65536). unfold hit. lia.
Qed.

Theorem pure_law : PureLaw.
Proof.
  intro f. apply full_grid.
Qed.

Lemma grid_succ d : grid (S d) = 2*grid d.
Proof.
  unfold grid. rewrite Nat2N.inj_succ, N.pow_succ_r; lia.
Qed.

Lemma grid_add a b : grid (a+b) = grid a * grid b.
Proof.
  unfold grid. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity.
Qed.

Lemma grid_pos d : 0 < grid d.
Proof.
  induction d; [reflexivity|]. rewrite grid_succ. lia.
Qed.

Lemma tips b d : score (fun _ => b) d = if b then grid d else 0.
Proof.
  induction d; [reflexivity|]. cbn [score]. rewrite IHd, grid_succ. destruct b; lia.
Qed.

Theorem tally_law : TallyLaw.
Proof.
  intro t. unfold allD,eqC. induction t as [b|a ha z hz]; intro d.
  - exact (tips b d).
  - destruct d as [|d]; [reflexivity|].
    change (score (run a) d + score (run z) d = yes a d + yes z d). now rewrite ha,hz.
Qed.

Lemma scale_hit m d z (p : 0<z) : hit (m*z) (d*z) <-> hit m d.
Proof.
  unfold hit.
  assert (pos : 0 < d*z <-> 0 < d) by nia.
  rewrite pos, !N.mul_assoc, <- !N.mul_le_mono_pos_r by assumption. tauto.
Qed.

Theorem depth_law : DepthLaw.
Proof.
  intros d m h. unfold leD.
  destruct (le_dec 23 d) as [ok|bad]; [exact ok|].
  pose proof (proj2 (scale_hit _ _ _ (grid_pos (22-d))) h) as H.
  rewrite <- grid_add in H. replace (d+(22-d))%nat with 22%nat in H by lia.
  change (hit (m*grid (22-d)) 4194304) in H. unfold hit in H. lia.
Qed.

Theorem first_law : FirstLaw.
Proof.
  intro m. change (hit m 8388608 <-> m=301983). unfold hit. lia.
Qed.

Lemma padded t : forall d b, (height t <= d)%nat ->
  yes t (d+b)=yes t d * grid b.
Proof.
  induction t as [vote|a ha c hc]; intros d b bound.
  - cbn [yes]. destruct vote; [apply grid_add|now rewrite N.mul_0_l].
  - destruct d as [|d]; cbn [height] in bound; [lia|].
    replace (S d + b)%nat with (S (d+b)) by lia. cbn [yes].
    rewrite ha, hc, N.mul_add_distr_r; [reflexivity|lia|lia].
Qed.

Lemma one_path k : forall t free d, (k <= height t)%nat ->
  pathBill k free d <= charge t free d.
Proof.
  induction k as [|k ih];intros t f d deep;[apply N.le_0_l|].
  destruct t as [b|a b];cbn [height] in deep;[lia|].
  cbn [pathBill charge]. apply N.add_le_mono_l.
  destruct (le_dec k (height a)) as [l|l].
  - pose proof (ih a (Nat.pred f) (Nat.pred d) l). lia.
  - pose proof (ih b (Nat.pred f) (Nat.pred d) ltac:(lia)). lia.
Qed.

Lemma charge_pad k : forall f d b, (k<=d)%nat ->
  pathBill k f (d+b) = pathBill k f d * grid b.
Proof.
  induction k as [|k ih]; intros f d b le; [reflexivity|].
  destruct d as [|d];[lia|].
  cbn [pathBill]. replace (Nat.pred (S d+b)) with (d+b)%nat by lia.
  rewrite ih, N.mul_add_distr_r by lia. unfold paid.
  destruct (Nat.eqb f 0); [rewrite grid_add|rewrite N.mul_0_l];reflexivity.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros t d fits H. unfold leD in fits.
  assert (a : (23 <= height t)%nat).
  { apply (depth_law (height t) (yes t (height t))).
    apply (proj1 (scale_hit _ _ _ (grid_pos (d-height t)))).
    rewrite <- padded by lia. rewrite <- grid_add.
    replace (height t + (d-height t))%nat with d by lia. exact H. }
  split; [exact a|].
  eapply N.le_trans; [|exact (one_path 23 t 16 d a)].
  pose proof (charge_pad 23 16 23 (d-23)%nat ltac:(lia)) as E.
  replace (23+(d-23))%nat with d in E by lia. rewrite E. apply N.le_refl.
Qed.

Theorem example_law : ExampleLaw.
Proof.
  assert (E : score (run choice) 23 = yes choice 23) by exact (tally_law choice 23%nat).
  split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
  rewrite E. apply (proj2 (first_law _)). reflexivity.
Qed.

Theorem minimum_law : MinimumLaw.
Proof.
  split.
  - intros m d H. unfold hit in H. unfold leC.
    assert (167*d < 4639*m) by lia.
    assert (250*m < 9*d) by lia. lia.
  - intro m. unfold iffP, hit, eqC. lia.
Qed.

Theorem nearby_law : NearbyLaw.
Proof.
  intros m d H. unfold hit in H. unfold both, given, leC. split.
  - intro u. destruct (N.le_gt_cases d 64807); [assumption|].
    assert (9*d=250*m+13) by lia. lia.
  - intro l. destruct (N.le_gt_cases 66446 d); [assumption|].
    assert (9*d=250*m+14) by lia. lia.
Qed.

Theorem endpoints_law : EndpointsLaw.
Proof.
  unfold EndpointsLaw, both, hit. lia.
Qed.

Theorem spare_law : SpareLaw.
Proof.
  intros m e he. unfold leC in he. unfold iffP, hit, fourCopies, both, eqC. lia.
Qed.

Lemma dry j : forall t free d, (free<=j)%nat -> charge t free d=0 -> active t j=0.
Proof.
  induction j as [|j ih]; intros t f d p z; destruct t as [b|a b]; try reflexivity.
  - replace f with O in z by lia. cbn [charge paid Nat.eqb] in z.
    pose proof (grid_pos d). lia.
  - cbn [charge] in z. cbn [active].
    rewrite (ih a (Nat.pred f) (Nat.pred d) ltac:(lia) ltac:(lia)),
            (ih b (Nat.pred f) (Nat.pred d) ltac:(lia) ltac:(lia)).
    reflexivity.
Qed.

Lemma spine k : forall t free d, (k <= height t)%nat ->
    charge t free d=pathBill k free d ->
    forall j, (free<=j)%nat -> active t j=oneUntil j k.
Proof.
  induction k as [|k ih]; intros t f d height_ok cheap j le.
  - rewrite (dry j t f d le cheap). unfold oneUntil.
    now rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_0_l j)).
  - destruct t as [b|a b]; cbn [height] in height_ok; [lia|].
    destruct j as [|j]; [reflexivity|].
    cbn [charge pathBill] in cheap.
    change (active a j + active b j = oneUntil j k).
    destruct (le_dec k (height a)) as [l|l].
    + pose proof (one_path k a (Nat.pred f) (Nat.pred d) l).
      rewrite (dry j b (Nat.pred f) (Nat.pred d) ltac:(lia) ltac:(lia)), N.add_0_r.
      apply (ih a (Nat.pred f) (Nat.pred d));lia.
    + pose proof (one_path k b (Nat.pred f) (Nat.pred d) ltac:(lia)).
      rewrite (dry j a (Nat.pred f) (Nat.pred d) ltac:(lia) ltac:(lia)), N.add_0_l.
      apply (ih b (Nat.pred f) (Nat.pred d));lia.
Qed.

Theorem spine_law : SpineLaw.
Proof.
  intros t d fit H cheap j lo.
  pose proof (proj1 (price_law t d fit H)) as deep.
  unfold leD in deep,fit.
  pose proof (charge_pad 23 16 23 (d-23)%nat ltac:(lia)) as E.
  replace (23+(d-23))%nat with d in E by lia.
  apply (spine 23 t 16 d deep); [rewrite E; exact cheap|exact lo].
Qed.

Lemma plus_fixed c d : forall f, sumCost (fun w => c+f w) d=grid d*c+sumCost f d.
Proof.
  induction d as [|d ih]; intro f.
  - cbn [sumCost]. change (c + f [] = 1*c+f []). lia.
  - cbn [sumCost]. rewrite (ih (fun w=>f (false::w))), (ih (fun w=>f (true::w))).
    rewrite grid_succ. nia.
Qed.

Lemma cost_nil d : sumCost (fun _ => 0) d=0.
Proof.
  induction d as [|d ih];[reflexivity|]. cbn [sumCost]. now rewrite ih.
Qed.

Theorem reading_law : ReadingLaw.
Proof.
  intro t. unfold allD, given, leD, eqC, measured.
  induction t as [b|a ha b hb]; intros f d ok.
  - exact (cost_nil d).
  - destruct d as [|d]; cbn [height] in ok; [lia|].
    set (c:=if Nat.eqb f 0 then 1 else 0).
    change (sumCost (fun w => c+used a (Nat.pred f) w) d +
            sumCost (fun w => c+used b (Nat.pred f) w) d =
      paid f (S d) + (charge a (Nat.pred f) d + charge b (Nat.pred f) d)).
    rewrite !plus_fixed,ha,hb by lia. unfold paid,c.
    rewrite grid_succ. destruct (Nat.eqb f 0); nia.
Qed.

Theorem receipt_law : ReceiptLaw.
Proof.
  pose proof (proj1 example_law) as H.
  unfold ReceiptLaw,eqC.
  rewrite (reading_law choice 16%nat 23%nat (Nat.le_refl _)).
  exact (proj2 (proj2 (proj2 example_law))).
Qed.

Lemma finished t : forall k, active t k=0 -> (height t<=k)%nat.
Proof.
  induction t as [b|a ha b hb]; intros k z; [cbn [height];lia|].
  destruct k as [|k]; [discriminate|]. cbn [active] in z.
  specialize (ha k ltac:(lia)). specialize (hb k ltac:(lia)).
  cbn [height]. lia.
Qed.

Lemma total_bound t : forall n, yes t n<=grid n.
Proof.
  induction t as [b|a ha b hb];intro n.
  - destruct b; cbn [yes];lia.
  - destruct n as [|n]; [apply N.le_0_l|].
    cbn [yes]. rewrite grid_succ. specialize (ha n). specialize (hb n). lia.
Qed.

Lemma interval t : forall k n, yes t k * grid n <= yes t (k+n) /\
    yes t (k+n) <= (yes t k + active t k)*grid n.
Proof.
  induction t as [v|a ha b hb]; intros k n.
  - cbn [yes active]. rewrite grid_add. destruct v; nia.
  - destruct k as [|k].
    + pose proof (total_bound (ask a b) n). change (0*grid n <= yes (ask a b) n /\
        yes (ask a b) n <= (0+1)*grid n). lia.
    + specialize (ha k n). specialize (hb k n).
      replace (S k+n)%nat with (S (k+n)) by lia. cbn [yes active]. nia.
Qed.

Theorem quota_law : QuotaLaw.
Proof.
  intros t d l H c.
  pose proof (proj1 (price_law t d l H)) as deep.
  assert (turn : active t 16=1) by exact (spine_law t d l H c 16%nat (Nat.le_refl _)).
  assert (gone : active t 23=0) by exact (spine_law t d l H c 23%nat ltac:(unfold leD;lia)).
  pose proof (finished _ _ gone) as upper.
  unfold leD in deep,l.
  assert (hit23 : hit (yes t 23) (grid 23)).
  { apply (proj1 (scale_hit _ _ _ (grid_pos (d-23)))).
    rewrite <- padded by lia. rewrite <- grid_add.
    replace (23+(d-23))%nat with d by lia. exact H. }
  assert (E : yes t 23=301983) by exact (proj1 (first_law _) hit23).
  pose proof (interval t 16 7) as A.
  change (yes t 16 * 128 <= yes t 23 /\ yes t 23 <= (yes t 16 + active t 16) * 128) in A.
  unfold both,eqD,eqC. lia.
Qed.

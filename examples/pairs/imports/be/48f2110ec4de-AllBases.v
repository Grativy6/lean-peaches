(* A common progression for any fixed finite list of bases.
   One stream of rows is chosen before the base or digit request. *)
From Stdlib Require Import List Arith ZArith Lia.
Require Import PolynomialRows PairCut NoLongRun SplitRows OddCarry SlopeAt TwoChoice OddSide HistoryLift.
Require RowScale.
Import ListNotations.
Open Scope nat_scope.

Definition panel (ms:list nat) := ms<>[] /\ forall m,In m ms -> 1<m.
Definition synced (ms:list nat) k b :=
  exists f,forall m, In m ms -> history m k b f.
Definition fresh (ms:list nat) k b :=
  forall d, exists n,k<n /\ forall m, In m ms ->
     RowScale.ways n k mod m^d=2^b mod m^d.

Open Scope Z_scope.
Fixpoint size (ms:list nat) := match ms with
| []=>1 | h::t=>Z.of_nat h*size t end.
Lemma size_pos ms : (forall m,In m ms -> (1<m)%nat) -> 0<size ms.
Proof.
  induction ms as [|m ms I];intro H;[reflexivity|]. cbn [size].
  apply Z.mul_pos_pos;[specialize (H m (or_introl eq_refl));lia|].
  apply I;intros;apply H;now right.
Qed.
Lemma size_for ms m : In m ms -> (Z.of_nat m|size ms).
Proof.
  induction ms as [|h ms I];[contradiction|].
  cbn [size];intros [<-|A];[apply Z.divide_factor_l|now apply Z.divide_mul_r,I].
Qed.

Lemma seed k D p : 0<D -> 0<p -> Z.Odd D -> Z.Odd p ->
   exists a, Z.of_nat k<a /\ (bits (Nat.log2 k)|a) /\ (D*p|a-Z.of_nat k).
Proof.
  intros DD PP OD OP. set (v:=bits (Nat.log2 k)).
  destruct (correct_ok (D*p) v (-Z.of_nat k) ltac:(nia)
       (cop _ _ (odd_times _ _ OD OP))) as [L H].
  set (c:=correct (D*p) v (-Z.of_nat k)) in *.
  exists (v*(c+(Z.of_nat k+1)*(D*p))).
  pose proof (positive (Nat.log2 k)) as V. fold v in V.
  split;[assert (0<D*p) by nia;nia|]. split;[apply Z.divide_factor_l|].
  replace (v*(c+(Z.of_nat k+1)*(D*p))-Z.of_nat k)
      with (-Z.of_nat k+v*c+v*(Z.of_nat k+1)*(D*p)) by ring.
  apply Z.divide_add_r;[exact H|apply Z.divide_factor_r].
Qed.

Lemma multiple_return price t k i : (price|bits t-1) ->
  (price|bits (k+t*i)-bits k).
Proof.
  intro H. induction i.
  - rewrite Nat.mul_0_r,Nat.add_0_r,Z.sub_diag. apply Z.divide_0_r.
  - replace (k+t*S i)%nat with (k+t*i+t)%nat by ring.
    rewrite (concat (k+t*i) t).
    replace (bits (k+t*i)*bits t-bits k)
        with (bits (k+t*i)*(bits t-1)+(bits (k+t*i)-bits k)) by ring.
    apply Z.divide_add_r;[now apply Z.divide_mul_r|exact IHi].
Qed.

Open Scope nat_scope.
Theorem progression ms k : panel ms -> 0<k ->
    exists t, 0<t /\ forall i,synced ms k (k+t*i).
Proof.
  intros [_ P] K.
  pose proof (proj2 (dp_pos (Z.of_nat k) k ltac:(lia)) K) as Slope.
  destruct (odd_parts _ Slope) as [w [D [DD [OD B]]]].
  rewrite Z.mul_comm in B.
  destruct (odd_parts (fact k*size ms) (Z.mul_pos_pos _ _ (fac_pos k) (size_pos ms P)))
    as [s [p [PP [OP Z0]]]].
  destruct (seed k D p DD PP OD OP) as [a [N [J V]]].
  destruct (turn (fee D p) ltac:(unfold fee;apply Z.mul_pos_pos;[exact DD|nia])
     (odd_times D _ OD (odd_times D p OD OP))) as [t [T R]].
  exists t;split;[exact T|]. intro i. exists (follows k D p w (k+t*i) a s).
  intros m M. apply (coherent _ _ _ _ _ s _ _ _ K DD PP OD OP B).
  - apply (initial k D p w _ _ B (multiple_return _ _ _ _ R) N J V).
  - rewrite <-Z0;apply Z.divide_factor_l.
  - now apply P.
  - rewrite <-Z0;apply Z.divide_mul_r;now apply size_for.
Qed.

Lemma first_base ms : panel ms -> exists m,In m ms /\ 1<m.
Proof.
  intros [N P]. destruct ms;[contradiction|].
  exists n;split;[now left|apply P;now left].
Qed.
Lemma forget ms k b : panel ms -> synced ms k b -> fresh ms k b.
Proof.
  intros P [f H] d. destruct (first_base _ P) as [q [Q U]].
  exists (f d);split;[exact (proj1 (H q Q) d)|].
  intros m V. exact (proj2 (proj2 (proj2 (H m V))) d).
Qed.
Lemma small ms k b : panel ms -> k<=1 -> 2*k<=b -> fresh ms k b -> realized k b.
Proof.
  intros P Q B H. destruct (first_base _ P) as [q [U V]].
  destruct k.
  - destruct (H (2^b)) as [n [L K]]. specialize (K q U).
    change (1 mod q^(2^b)=2^b mod q^(2^b)) in K.
    pose proof (Nat.pow_gt_lin_r q (2^b) V).
    pose proof (Nat.pow_nonzero 2 b ltac:(lia)).
    rewrite !Nat.mod_small in K by lia. exists 1;split;[lia|exact K].
  - assert (k=0) by lia. subst k. exists (2^b-1).
    pose proof (Nat.pow_gt_lin_r 2 b ltac:(lia)).
    rewrite one. lia.
Qed.

(* A real solution also has unbounded consistent copies, even at k=0. *)
Lemma real_copies ms k b : panel ms -> realized k b -> synced ms k b.
Proof.
  intros P [n [N E]]. destruct (first_base _ P) as [q [Q V]].
  assert (L:(1<size ms)%Z) by
    (pose proof (Z.divide_pos_le _ _ (size_pos ms (proj2 P)) (size_for ms q Q));lia).
  pose proof (fac_pos k) as A.
  set (x:=fun i=>(Z.of_nat n+fact k*size ms^Z.of_nat i)%Z).
  assert (U:forall i,(Z.of_nat k<x i)%Z).
  { intro i. unfold x. pose proof (Z.pow_pos_nonneg (size ms) (Z.of_nat i) ltac:(lia) ltac:(lia)). nia. }
  exists (fun d=> Z.to_nat (x d)). intros m M. pose proof (proj2 P m M) as Pm.
  assert (C:forall d j, d<=j -> (Z.of_nat (m^d)|size ms^Z.of_nat j)%Z).
  { intros d j D. rewrite Nat2Z.inj_pow.
    eapply Z.divide_trans;[apply lift_power,size_for;exact M|now apply nested_power]. }
  split.
  - intro d. specialize (U d);lia.
  - split.
    + intros d j D. apply Z2Nat.inj_lt;[specialize (U d);lia|specialize (U j);lia|].
      unfold x. apply Z.add_lt_mono_l,Z.mul_lt_mono_pos_l;auto.
      apply Z.pow_lt_mono_r;lia.
    + split.
      * intros d j D. apply agree;[pose proof (Nat.pow_nonzero m d ltac:(lia));lia|].
        pose proof (U d);pose proof (U j). rewrite !Z2Nat.id by lia.
        unfold x. replace (Z.of_nat n + fact k*size ms^Z.of_nat j -
          (Z.of_nat n + fact k*size ms^Z.of_nat d))%Z with
          (fact k*size ms^Z.of_nat j - fact k*size ms^Z.of_nat d)%Z by ring.
        apply Z.divide_sub_r;apply Z.divide_mul_r, C;lia.
      * intro d. apply agree;[pose proof (Nat.pow_nonzero m d ltac:(lia));lia|].
        apply (proj1 (Z.mul_divide_cancel_l _ _ (fact k) ltac:(lia))).
        rewrite Z.mul_sub_distr_l,<-E,<-!poly_eq,Z2Nat.id by (specialize (U d);lia).
        destruct (rise _ _ _ (dp_ok (Z.of_nat n) k) (x d)) as [t T].
        rewrite T. replace (x d-Z.of_nat n)%Z with (fact k*size ms^Z.of_nat d)%Z by (unfold x;ring).
        rewrite Z.add_simpl_l. apply Z.divide_mul_l,Z.mul_divide_mono_l,C;lia.
Qed.

(* Every block of a fixed length in one chosen exponent progression
   contains a false match. We do not need a last hit theorem. *)
Theorem sliding ms k : panel ms -> 2<=k ->
   exists t,0<t /\ exists r,forall j,exists i, i<=r /\
    let b:=k+t*(j+k*i) in synced ms k b /\ ~realized k b.
Proof.
  intros P K. destruct (progression ms k P ltac:(lia)) as [t [T H]].
  exists t;split;[assumption|]. exists (S (seats k (bits t))). intro j.
  destruct (nearby_miss k t (k+t*j) K T) as [i [I D]].
  exists i. split;[assumption|]. split;[apply H|].
  replace (k+t*(j+k*i)) with (terms (k+t*j) k t i) by (unfold terms;ring).
  assumption.
Qed.
Theorem misses ms k h : panel ms -> 2<=k ->
   exists b,h<b /\ synced ms k b /\ ~realized k b.
Proof.
  intros P K. destruct (sliding ms k P K) as [t [T [r H]]].
  destruct (H (S h)) as [i [_ G]].
  exists (k+t*(S h+k*i));split;[nia|exact G].
Qed.

Lemma tests_exact ms k (view:list nat->nat->nat->Prop) :
   panel ms -> (forall b,synced ms k b -> view ms k b) ->
   (forall b,view ms k b -> fresh ms k b) ->
   ((forall b,2*k<=b -> (view ms k b <-> realized k b)) <-> k<=1).
Proof.
  intros P L R. split.
  - intro All. destruct (le_dec k 1);[assumption|].
    destruct (misses ms k (2*k) P ltac:(lia)) as [b [B [Y N]]].
    exfalso. apply N,(proj1 (All b ltac:(lia))),L;assumption.
  - intros K b B. split;intro G.
    + apply (small _ _ _ P K B),R;assumption.
    + apply L,real_copies;assumption.
Qed.
Theorem exact_panel ms k : panel ms ->
   ((forall b, 2*k<=b -> (synced ms k b <-> realized k b)) <-> k<=1).
Proof. intro P; apply tests_exact;auto;intros;now apply forget. Qed.
Theorem exact_fresh ms k : panel ms ->
   ((forall b, 2*k<=b -> (fresh ms k b <-> realized k b)) <-> k<=1).
Proof. intro P; apply tests_exact;auto;intros;now apply forget. Qed.

(* The first non-halfway row that passes the weak 274-bit reading. *)
From Stdlib Require Import List ZArith Lia.
Require Import CheckPascal PolynomialRows SplitRows CertifiedRows ProofRows135.
Require SurveyRows.
Import ListNotations.
Open Scope Z_scope.

Lemma test_iff k w x : (0<k)%nat ->
    test k w [x]=true <-> (bits (2*k+w) | poly k x).
Proof.
  intro K. split;[intro E;apply (test_ok _ _ _ E);now left|].
  intro D. unfold test. cbn [forallb]. rewrite Bool.andb_true_r,Z.eqb_eq.
  pose proof (proj2 (sweep_ok (2*k+w) x k)) as Q.
  assert (P:0 < bits (2*k+w)) by apply positive.
  set (y:=snd (sweep (Z.ones (Z.of_nat (2*k+w))) x k)) in *.
  assert (T:0<=y<bits (2*k+w)).
  { unfold y. destruct k;[lia|]. cbn [sweep]. destruct (sweep _ _ k) as [a b]. cbn [snd].
      rewrite Z.land_ones by lia. apply Z.mod_pos_bound;exact P. }
  destruct D as [a A], Q as [b B].
  assert (E:y=(a-b)*bits (2*k+w)) by nia.
  destruct (Z_le_gt_dec (a-b) 0) as [L|L].
  - pose proof (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ P) L). lia.
  - assert (H:1<=a-b) by lia.
    pose proof (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ P) H). lia.
Qed.

Lemma true_depth n k w :
   (exists v,fact k=bits w*(2*v+1)) ->
   ((bits (2*k+w) | poly k (Z.of_nat n)) <-> Nat.divide (2^(2*k)) (RowScale.ways n k)).
Proof.
  intros [u U]. rewrite poly_eq,concat,U. split.
  - intros [m M]. apply uncast. rewrite Nat2Z.inj_pow.
    change (bits (2*k)|Z.of_nat (RowScale.ways n k)).
    apply (discard _ u). exists m.
    apply (proj1 (Z.mul_cancel_l _ _ (bits w) (nonzero w))).
    rewrite Z.mul_assoc,M;ring.
  - intro D. apply cast_div in D. rewrite Nat2Z.inj_pow in D.
    change (bits (2*k)|Z.of_nat (RowScale.ways n k)) in D.
    destruct D as [m ->]. exists ((2*u+1)*m). ring.
Qed.

Definition endpoint : Z := 0xfe46f7ee8b9d84ab80db2c3ac34dfaf291e684de9944981d9063ed1adfc7db87484.
Lemma range : 0<=endpoint<bits 273.
Proof. vm_compute. split;easy. Qed.
Lemma shape137 : shape 137 134 1 273 0 rows137=true.
Proof. vm_compute;reflexivity. Qed.
Lemma exact_factor : exists v,fact 137=bits 134*(2*v+1).
Proof. exists ((fact 137/bits 134)/2). vm_compute;reflexivity. Qed.
Lemma first_two : test 137 134 [275;endpoint]=true.
Proof. vm_compute;reflexivity. Qed.

Lemma shortlist :
    forallb (fun x=>
      let y:=x mod bits 273 in
      if endpoint <? y then true else if y=?275 then true else
        if y=?endpoint then true else negb (test 137 134 [y]))
      rows137 = true.
Proof. vm_compute; reflexivity. Qed.

Lemma low n : 0<=n<=endpoint ->
   ((bits (2*137+134)|poly 137 n) <-> n=275 \/ n=endpoint).
Proof.
  intro N. split;[intro H|intro E;apply (test_ok _ _ _ first_two);
    destruct E as [->| ->];simpl;auto].
  destruct (Z.eq_dec n 275) as [->|X];[now left|].
  destruct (Z.eq_dec n endpoint) as [->|Y];[now right|exfalso].
  apply (deep_near _ _ _ _ _ _ deep137 shape137 _ H).
  intros x M T. destruct (residue _ _ n (proj1 N) T) as [j [J E]].
  pose proof (Z.mod_pos_bound x _ (positive 273)) as K.
  assert (A:n=x mod bits 273).
  { pose proof range as U. destruct (Z.eq_dec j 0) as [Z|Z];[rewrite Z in E;lia|].
    assert (L:1<=j) by lia.
    pose proof (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ (positive 273)) L).
    lia. }
  pose proof (proj1 (forallb_forall _ _) shortlist _ M) as R.
  cbv beta zeta in R. rewrite <-A,(proj2 (Z.ltb_ge _ _) (proj2 N)),
    (proj2 (Z.eqb_neq _ _) X),(proj2 (Z.eqb_neq _ _) Y) in R.
  assert (P:test 137 134 [n]=true) by (apply test_iff;[lia|exact H]).
  rewrite P in R. discriminate.
Qed.

Lemma endpoint_cast : Z.of_nat (Z.to_nat endpoint)=endpoint.
Proof. apply Z2Nat.id. exact (proj1 range). Qed.

Theorem at_edge n : (n<=Z.to_nat endpoint)%nat ->
  (Nat.divide (2^274) (RowScale.ways n 137) <-> n=275%nat \/ n=Z.to_nat endpoint).
Proof.
  intro K. apply Nat2Z.inj_le in K. rewrite endpoint_cast in K.
  rewrite <- (true_depth n 137 134 exact_factor).
  rewrite (low _ (conj (Nat2Z.is_nonneg n) K)).
  rewrite <- (Nat2Z.inj_iff n 275),<- (Nat2Z.inj_iff n (Z.to_nat endpoint)), endpoint_cast. reflexivity.
Qed.

Theorem rejected : ~ RowScale.hit (Z.to_nat endpoint) 137.
Proof.
  intro H.
  pose proof (proj1 (SurveyRows.only 137 _ ltac:(lia) (Nat.le_refl 137)
     (ex_intro _ 68%nat eq_refl)) H) as E.
  apply (f_equal Z.of_nat) in E. rewrite endpoint_cast in E. vm_compute in E. discriminate.
Qed.

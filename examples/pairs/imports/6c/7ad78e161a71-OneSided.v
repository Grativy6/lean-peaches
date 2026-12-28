(* A high center is enough. All three neighbors remain exact.
   The proof of sufficient is the generic implication used in
   FourSites.obstruction, separated here to cover a one-sided test. *)
From Stdlib Require Import Arith ZArith List Lia Ring.
Require Import PolynomialRows SplitRows ThreeCorners SplitForm FourSites
  Segment FourSums ScanWidth.
Open Scope Z_scope.
Lemma sufficient k f :
    (0<k)%nat -> form k 1 f -> (forall n,f (C (Z.of_nat n))=C (poly k (Z.of_nat n))) ->
    (~near_roots k f) -> shortage k.
Proof.
  intros K F A D q rs R B.
  destruct (le_dec (length rs+2) k) as [ok|fail];[assumption|exfalso].
  apply D. intro M.
  set (xs:=firstn (k-1) rs).
  assert (T:xs++skipn (k-1) rs=rs) by apply firstn_skipn.
  assert (U:NoDup xs).
  { apply (NoDup_app_remove_r _ (skipn (k-1) rs));now rewrite T. }
  assert (L:length xs=(k-1)%nat) by (unfold xs;rewrite length_firstn;lia).
  destruct (representatives k q xs (M+q*(k-1))
    ltac:(intros r X;apply B;rewrite <-T;apply in_or_app;auto))
    as [ns [Y H]].
  set (v:=map Z.of_nat ns).
  assert (W:length v=(k-1)%nat).
  { unfold v;rewrite length_map. rewrite <-Y,length_map in L;assumption. }
  assert (P:separate q v).
  { unfold separate,v. rewrite map_map.
    replace (map (fun x=>Z.of_nat x mod bits q) ns) with (map Z.of_nat xs).
    - apply NoDup_map_NoDup_ForallPairs;[intros x y _ _;lia|exact U].
    - rewrite <-Y,map_map. apply map_ext;intro n;rewrite Nat2Z.inj_mod,Nat2Z.inj_pow;reflexivity. }
  replace k with (S (length v)) by lia.
  apply (factor_list v M q);[now replace (S (length v)) with k by lia|assumption|].
  intros z Z0. unfold v in Z0. apply in_map_iff in Z0. destruct Z0 as [n [<- N]].
  rewrite A,high_c,W. exact (H n N).
Qed.

Lemma through k a d h n :
    (h<=n)%nat -> high (S h) (sum k a d h) -> high (S h) (sum k a d n).
Proof.
  intros L T. induction L;[assumption|].
  cbn [sum]. apply high_add;[now apply high_left|].
  apply high_right;rewrite high_c. unfold entry,weight.
  apply Z.divide_mul_l,Z.divide_mul_l,Z.divide_mul_r,raise_bits;lia.
Qed.

Lemma at_least k b a d h e :
   ending k b e -> (h<=b)%nat ->
   (forall i,(0<i<=h)%nat -> fit e a d h i) ->
   high (S h) (sum b a d h) -> high (S h) (sum k a d k).
Proof.
  intros E H F A. assert (K:(b<=k)%nat) by (destruct E as [t ->];lia).
  apply through;[lia|].
  replace (sum k a d h) with ((sum k a d h-@sum b a d h)+@sum b a d h) by ring.
  apply high_add;[exact (complete _ _ _ _ _ _ _ E F)|assumption].
Qed.

Lemma actual_min k a d h : high h (sum k a d k) ->
   high (total a d k+h) (C (bits d)*@C (phase k)*@amount k (focus a d)).
Proof.
  intros [z Z0]. exists z. rewrite concat,ctimes,<- (Rmul_assoc ringE),<-interpolate.
  rewrite normalized,Z0;ring.
Qed.
Lemma measured_equal k rs M a d h :
  (forall z,near M (amount k z) (factors rs z)) ->
  measured k a d h -> (total a d k+h<M)%nat ->
  (bill a d rs+d=total a d k+h)%nat.
Proof.
  intros H A L. destruct (actual _ _ _ _ A) as [N P].
  pose proof (close_layer (amount k) rs M a d (total a d k+h-d) H ltac:(lia) P). lia.
Qed.
Lemma measured_lower k rs M a d h :
  (forall z,near M (amount k z) (factors rs z)) ->
  high h (sum k a d k) -> (total a d k+h<M)%nat ->
  (total a d k+h<=bill a d rs+d)%nat.
Proof.
  intros H A L.
  set (b:=bill a d rs). destruct (le_dec (total a d k+h) (b+d)) as [V|V];[exact V|].
  assert (Q:layer b (amount k (focus a d))).
  { apply (layer_transport _ _ _ (pay a d rs)).
    eapply high_down;[|apply H]. lia. }
  pose proof (product _ _ _ _ (product _ _ _ _ (base d) (sign k)) Q) as P.
  exfalso. apply (proj2 (layer_exact _ _ P)).
  eapply high_down;[|apply (actual_min _ _ _ _ A)]. lia.
Qed.

Theorem lower_test k a d i j l r :
  (0<k)%nat -> measured k a d i -> high j (sum k a (S d) k) ->
  measured k a (S (S d)) l -> measured k (a+bits (S d)) (S (S d)) r ->
  (i+l+r<=3*j)%nat -> shortage k.
Proof.
  intros K P Q L R X.
  apply (sufficient k (amount k) K (amount_form k) (fun n=>amount_at _ _)).
  intro H. destruct (H (S ((total a d k+i)+(total a (S d) k+j)+(total a (S (S d)) k+l)+
    (total (a+bits (S d))%Z (S (S d)) k+r)))) as [rs [_ W]].
  pose proof (measured_equal _ _ _ _ _ _ W P ltac:(lia)) as A.
  pose proof (measured_lower _ _ _ _ _ _ W Q ltac:(lia)) as B.
  pose proof (measured_equal _ _ _ _ _ _ W L ltac:(lia)) as U.
  pose proof (measured_equal _ _ _ _ _ _ W R ltac:(lia)) as V.
  pose proof (conservation a d rs) as F. pose proof (total_balanced k a d) as T.
  unfold rule in F,T. lia.
Qed.

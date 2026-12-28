(* Every product of linear factors satisfies the same conservation
   rule at a parent, a node and the node's two children. *)
From Stdlib Require Import List Arith ZArith Lia Ring.
Require Import PolynomialRows SplitRows ThreeCorners SplitForm.
Import ListNotations.
Open Scope Z_scope.

Fixpoint bill (a:Z) d (rs:list Z) :=
   match rs with []=>O | r::t=>(height (a-r) d+bill a d t)%nat end.
Lemma pay a d rs : layer (bill a d rs) (factors rs (focus a d)).
Proof.
  induction rs as [|x t I];[exact simple|].
  exact (product _ _ _ _ (factor_read a d x) I).
Qed.
Definition rule (f:Z->nat->nat) a d :=
  (3*f a (S d)=f a d+f a (S (S d))+f (a+bits (S d))%Z (S (S d)))%nat.
Lemma conservation a d rs : rule (fun b j=>bill b j rs) a d.
Proof.
  unfold rule. induction rs as [|x t I];[reflexivity|]. cbn [bill].
  pose proof (balance (a-x) d).
  replace (a+bits (S d)-x) with (a-x+bits (S d)) by ring;lia.
Qed.

Definition near_roots k f :=
   forall M:nat, exists rs,length rs=k /\ forall z, near M (f z) (factors rs z).
Definition discrepancy (f:expression) a d :=
  exists i j l r,
    layer i (f (focus a d)) /\
    layer j (f (focus a (S d))) /\
    layer l (f (focus a (S (S d)))) /\
    layer r (f (focus (a+bits (S d)) (S (S d)))) /\ (3*j<>i+l+r)%nat.
Lemma close_layer f rs M a d v :
   (forall z,near M (f z) (factors rs z)) -> (v<M)%nat ->
   layer v (f (focus a d)) -> v=bill a d rs.
Proof.
  intros H L A. refine (same_layer _ _ _ _ (pay a d rs)).
  apply (layer_transport _ _ _ A). unfold near.
  replace (factors rs (focus a d)-@f (focus a d)) with
    ((C 0-@C 1)*@(f (focus a d)-@factors rs (focus a d))) by ring.
  apply high_left. eapply high_down;[exact L|apply H].
Qed.
Lemma unmatched k f a d : discrepancy f a d -> ~near_roots k f.
Proof.
  intros [i [j [l [r [P [Q [R [S0 X]]]]]]]] H.
  destruct (H (S (i+j+l+r))) as [rs [_ T]].
  apply X. rewrite (close_layer _ _ _ _ _ i T ltac:(lia) P),
     (close_layer _ _ _ _ _ j T ltac:(lia) Q),
     (close_layer _ _ _ _ _ l T ltac:(lia) R),
     (close_layer _ _ _ _ _ r T ltac:(lia) S0).
  exact (conservation a d rs).
Qed.

Definition reaches (k q r:nat) := forall m:nat,exists n:nat,
    (n mod 2^q=r)%nat /\ (bits m|poly k (Z.of_nat n)).
Definition shortage (k:nat) := forall q (xs:list nat), NoDup xs ->
    (forall r,In r xs -> reaches k q r) -> (length xs+2<=k)%nat.

Lemma representatives k q xs M :
   (forall r,In r xs -> reaches k q r) ->
   exists ns:list nat, map (fun n=>(n mod 2^q)%nat) ns=xs /\
     (forall n,In n ns -> (bits M|poly k (Z.of_nat n))).
Proof.
  induction xs as [|r xs I];intro H.
  - exists [];split;[reflexivity|intros n N;contradiction].
  - destruct (H r (or_introl eq_refl) M) as [n [N X]].
    destruct (I ltac:(intros;apply H;now right)) as [ns [J W]].
    exists (n::ns);split.
    + cbn [map]. rewrite N,J;reflexivity.
    + intros m [<-|Y];auto.
Qed.

Theorem obstruction k f a d :
    (0<k)%nat -> form k 1 f -> (forall n,f (C (Z.of_nat n))=C (poly k (Z.of_nat n))) ->
    discrepancy f a d -> shortage k.
Proof.
  intros K F A D q rs R B.
  destruct (le_dec (length rs+2) k) as [ok|fail];[assumption|exfalso].
  apply (unmatched k _ _ _ D). intro M.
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

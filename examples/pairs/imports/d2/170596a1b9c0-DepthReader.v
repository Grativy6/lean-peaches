(* Decode a saturated count table using only the current count and one
   bit. Search the finite prefix. Every later index has the tail value. *)
From Stdlib Require Import List Arith ZArith Lia.
Require Import OrbitCounts SixTables.
Import ListNotations.
Open Scope nat_scope.

Definition menu k := k=14 \/ k=29 \/ k=46 \/ k=27 \/ k=91 \/ k=123.
Definition reader k (f:nat->bool) := exists read:nat->bool->nat->nat,
  forall b j, read (seen k b) (f b) j=seen k (b+j).
Definition works (f:nat->bool) := forall k,menu k -> reader k f.

Definition pairs : list (nat*nat) := [(6,7);(8,9);(10,11);(12,13);(14,15);(16,17);(18,19);(9,11)].
Definition separates (f:nat->bool) := forall i j,In (i,j) pairs -> f i<>f j.

Definition possible i j :=
   existsb (fun t=> (Nat.eqb i (fst t) && Nat.eqb j (snd t))%bool) pairs.
Definition clean m (xs:list Z) :=
  forallb (fun j=>forallb (fun i=>
   (negb (Z.eqb (nth i xs 0%Z) (nth j xs 0%Z)) ||
    (Nat.ltb j m && possible i j))%bool) (seq 0 j)) (seq 0 (S m)).

Lemma enough_info m xs : clean m xs=true ->
  forall i j,i<j -> j<=m -> nth i xs 0%Z=nth j xs 0%Z ->
  j<m /\ In (i,j) pairs.
Proof.
  unfold clean. rewrite forallb_forall. intros E i j L U C.
  specialize (E j ltac:(apply in_seq;lia)). rewrite forallb_forall in E.
  specialize (E i ltac:(apply in_seq;lia)).
  rewrite C,Z.eqb_refl in E. cbn [negb orb] in E.
  rewrite Bool.andb_true_iff,Nat.ltb_lt in E. destruct E as [B P].
  unfold possible in P. rewrite existsb_exists in P.
  destruct P as [[a b] [I K]]. cbn [fst snd] in K.
  rewrite Bool.andb_true_iff,!Nat.eqb_eq in K. destruct K as [-> ->]. now split.
Qed.

Lemma distinguish k m xs f : model k m xs -> clean m xs=true -> separates f ->
  forall x y,seen k x=seen k y -> f x=f y -> Nat.min x m=Nat.min y m.
Proof.
  intros M C S x y E Y. apply (f_equal Z.of_nat) in E. rewrite !M in E.
  assert (Z:forall i j,Nat.min i m<Nat.min j m ->
    nth (Nat.min i m) xs 0%Z=nth (Nat.min j m) xs 0%Z -> f i=f j -> False).
  { intros i j B H R.
    destruct (enough_info _ _ C _ _ B (Nat.le_min_r _ _) H) as [P Q].
    replace (Nat.min i m) with i in Q by lia. replace (Nat.min j m) with j in Q by lia.
    exact (S i j Q R). }
  destruct (Nat.lt_trichotomy (Nat.min x m) (Nat.min y m)) as [A|[A|A]].
  - exfalso. exact (Z x y A E Y).
  - exact A.
  - exfalso. exact (Z y x A (eq_sym E) (eq_sym Y)).
Qed.

Fixpoint lookup (p:nat->bool) (m:nat) : option nat :=
  match m with O=>None | S t=>if p t then Some t else lookup p t end.
Lemma lookup_ok p m :
  match lookup p m with
  | Some i=>p i=true
  | None=>forall i,i<m -> p i=false
  end.
Proof.
  induction m;[cbn [lookup];intros;lia|].
  cbn [lookup]. destruct (p m) eqn:E;[easy|].
  destruct (lookup p m);[easy|]. intros i J. destruct (Nat.eq_dec i m);[now subst|apply IHm;lia].
Qed.

Definition current k (f:nat->bool) u v i :=
   (Nat.eqb (seen k i) u && Bool.eqb (f i) v)%bool.
Definition index k f u v m :=
   match lookup (current k f u v) m with Some i=>i | None=>m end.

Lemma identify k m xs f :
    model k m xs -> clean m xs=true -> separates f ->
    forall b,Nat.min (index k f (seen k b) (f b) m) m=Nat.min b m.
Proof.
  intros T C S b. unfold index.
  pose proof (lookup_ok (current k f (seen k b) (f b)) m) as E.
  destruct (lookup _ _) as [i|].
  - unfold current in E. rewrite Bool.andb_true_iff,Nat.eqb_eq,Bool.eqb_true_iff in E.
    apply (distinguish _ _ _ _ T C S);tauto.
  - destruct (le_dec m b);[lia|]. specialize (E b ltac:(lia)).
    unfold current in E. rewrite Nat.eqb_refl,Bool.eqb_reflx in E. discriminate.
Qed.

Lemma decode k m xs f :
    model k m xs -> clean m xs=true -> separates f -> reader k f.
Proof.
  intros T C S. exists (fun u v j=>seen k (index k f u v m+j)).
  intros b j. pose proof (identify _ _ _ _ T C S b) as E.
  apply Nat2Z.inj. rewrite !T. f_equal. lia.
Qed.

Theorem fits_all f : separates f -> works f.
Proof.
  intros T k K. destruct K as [->|[->|[->|[->|[->| ->]]]]].
  - apply (decode _ _ _ _ all14);[vm_compute;reflexivity|exact T].
  - apply (decode _ _ _ _ all29);[vm_compute;reflexivity|exact T].
  - apply (decode _ _ _ _ all46);[vm_compute;reflexivity|exact T].
  - apply (decode _ _ _ _ all27);[vm_compute;reflexivity|exact T].
  - apply (decode _ _ _ _ all91);[vm_compute;reflexivity|exact T].
  - apply (decode _ _ _ _ all123);[vm_compute;reflexivity|exact T].
Qed.

Lemma needed f k m xs i j :
   works f -> menu k -> model k m xs ->
   nth (Nat.min i m) xs 0%Z=nth (Nat.min j m) xs 0%Z ->
   nth (Nat.min (i+1) m) xs 0%Z<>nth (Nat.min (j+1) m) xs 0%Z ->
   f i<>f j.
Proof.
  intros W K T E D C. destruct (W k K) as [read R].
  assert (X:seen k i=seen k j) by (apply Nat2Z.inj;now rewrite !T).
  apply D. rewrite <- !T,<- (R i),<- (R j),X,C. reflexivity.
Qed.

Theorem requires_all f : works f -> separates f.
Proof.
  intros W i j M. unfold pairs in M. cbn [In] in M.
  destruct M as [M|[M|[M|[M|[M|[M|[M|[M|F]]]]]]]];try contradiction;
    inversion M;subst i j.
  - eapply (needed f 14 _ _ _ _ W ltac:(unfold menu;lia) all14);vm_compute;[reflexivity|discriminate].
  - eapply (needed f 29 _ _ _ _ W ltac:(unfold menu;lia) all29);vm_compute;[reflexivity|discriminate].
  - eapply (needed f 29 _ _ _ _ W ltac:(unfold menu;lia) all29);vm_compute;[reflexivity|discriminate].
  - eapply (needed f 29 _ _ _ _ W ltac:(unfold menu;lia) all29);vm_compute;[reflexivity|discriminate].
  - eapply (needed f 29 _ _ _ _ W ltac:(unfold menu;lia) all29);vm_compute;[reflexivity|discriminate].
  - eapply (needed f 29 _ _ _ _ W ltac:(unfold menu;lia) all29);vm_compute;[reflexivity|discriminate].
  - eapply (needed f 29 _ _ _ _ W ltac:(unfold menu;lia) all29);vm_compute;[reflexivity|discriminate].
  - eapply (needed f 46 _ _ _ _ W ltac:(unfold menu;lia) all46);vm_compute;[reflexivity|discriminate].
Qed.

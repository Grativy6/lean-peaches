(* Give a name to each role. No identification of proof terms and
   no functional extensionality are required for graph isomorphism. *)
From Stdlib Require Import Arith List Lia Bool.
Require Import Readers Neighbour VisibleRows FixedObserver.
Import ListNotations.

Definition link (D L:Labels) (f:V D->V L) :=
    (forall i j, f i=f j->i=j) /\ (forall x, exists i,f i=x).
Definition layout D L (E:V D->V D->bool) (g:Graph L) (f:V D->V L) :=
   link D L f /\ forall i j,adj L g (f i) (f j)=E i j.
Definition same_shape L (g h:Graph L) := exists f,layout L L (adj L g) h f.
Definition valid L (c:code (problem L 2)) :=
   sufficient (problem L 2) c /\ forall g h,same_shape L g h -> c g=c h.
Definition active_pair L := exists g, acts L g.
Definition free L :=
   exists g h, acts L g /\ acts L h /\
    forall a b:bool, exists c,valid L c /\ c g=a /\ c h=b.
Definition all_four L :=
   exists c,valid L c /\ forall a b:bool,exists g,acts L g /\ leaf L g=a /\ c g=b.

Fixpoint rank {X:Type} (eq:forall a b:X, {a=b}+{a<>b}) x xs :=
  match xs with []=>0 | y::ys=>if eq x y then 0 else S (rank eq x ys) end.

Lemma slot {X:Type} eq (x d:X) xs :
  In x xs -> rank eq x xs<length xs /\ nth (rank eq x xs) xs d=x.
Proof.
  induction xs as [|u us I];[easy|].
  cbn [rank];destruct (eq x u);cbn;[subst;auto with arith|].
  intros [D|Y];[congruence|]. specialize (I Y);split;[lia|tauto].
Qed.
Lemma once_rank {X:Type} eq (d:X) xs i :
   NoDup xs -> i<length xs -> rank eq (nth i xs d) xs=i.
Proof.
  revert i;induction xs;intros [|i] U L;cbn in L;try lia.
  - cbn;destruct (eq a a);congruence.
  - cbn. apply NoDup_cons_iff in U as [N D]. destruct (eq (nth i xs d) a).
    + exfalso;apply N. subst a;apply nth_In;lia.
    + f_equal;apply IHxs;[assumption|lia].
Qed.

Lemma assign D L : length (names D)=length (names L) ->
    0<length (names L) -> exists f,link D L f.
Proof.
  intros T H.
  assert (pick:forall M,0<length (names M)->exists a:V M,True).
  { intros M U. destruct (names M);[cbn in *;lia|eauto]. }
  destruct (pick D ltac:(lia)) as [i _], (pick L H) as [x _].
  exists (fun a=>nth (rank (eqV D) a (names D)) (names L) x).
  split.
  - intros a b E. destruct (slot (eqV D) a i _ (every D a)) as [A R],
         (slot (eqV D) b i _ (every D b)) as [B S].
    apply (proj1 (NoDup_nth _ x) (once L)) in E;[congruence|lia|lia].
  - intro y;destruct (slot (eqV L) y x _ (every L y)) as [A B].
    exists (nth (rank (eqV L) y (names L)) (names D) i).
    rewrite once_rank by (try apply once;lia). exact B.
Qed.

Lemma reverse_link D L f : link D L f -> 0<length (names D) ->
   exists u, (forall v,u (f v)=v) /\ (forall x,f (u x)=x).
Proof.
  intros [I S0] H.
  assert (a:exists a:V D,True).
  { destruct (names D);[cbn in *;lia|eauto]. }
  destruct a as [z _].
  set (u:=fun x=>nth (rank (eqV L) x (map f (names D))) (names D) z).
  assert (V:forall x,f (u x)=x).
  { intro x;unfold u. rewrite <-map_nth.
    assert (M:In x (map f (names D))) by (destruct (S0 x) as [i <-];apply in_map,every).
    exact (proj2 (slot (eqV L) x (f z) _ M)). }
  exists u;split;[intro v;apply I,V|exact V].
Qed.

Lemma match_order D L (f:V D->V L) :
    NoDup (map f (names D)) -> length (names L)<=length (names D) -> link D L f.
Proof.
  intros T H;split.
  - intros x y E. destruct (In_nth _ _ x (every D x)) as [i [I U]],
       (In_nth _ _ x (every D y)) as [j [J W]].
    assert (M:i=j).
    { apply (proj1 (NoDup_nth _ (f x)) T);try (rewrite length_map;lia).
      rewrite !map_nth,U,W;assumption. }
    congruence.
  - intro v. assert (K:incl (names L) (map f (names D))).
    { apply NoDup_length_incl;[exact T|rewrite length_map;assumption|intros x _;apply every]. }
    specialize (K _ (every L v));rewrite in_map_iff in K;firstorder.
Qed.

Lemma nodup_image {X Y:Type} (f:X->Y) xs :
   (forall a b, f a=f b -> a=b) -> NoDup xs -> NoDup (map f xs).
Proof.
  intros I T;induction T;cbn;constructor;[|assumption].
  rewrite in_map_iff;intros [y [U Y0]];apply I in U;subst;contradiction.
Qed.
Lemma filter_size D L f p q :
   link D L f -> (forall i,p i=q (f i)) ->
   length (filter p (names D))=length (filter q (names L)).
Proof.
  intros [I S0] E. rewrite <- (length_map f).
  assert (K:forall x,In x (map f (filter p (names D))) <-> In x (filter q (names L))).
  { intro x;rewrite in_map_iff,filter_In;split.
    - intros [i [<- G]]. apply filter_In in G as [_ B]. split;[apply every|now rewrite <-E].
    - intros [_ Q]. destruct (S0 x) as [i <-].
      exists i;rewrite filter_In,E;repeat split;[apply every|assumption]. }
  apply Nat.le_antisymm;apply NoDup_incl_length;try (apply nodup_image;[assumption|]);
    try (apply NoDup_filter,once).
  - intros x X;apply K,X.
  - intros x X;apply K,X.
Qed.
Lemma at_degree D L E g f : layout D L E g f ->
    forall i,deg L g (f i)=length (neighbours D E i).
Proof.
  intros [T R] i. symmetry. apply (filter_size D L f _ _ T);intro j;symmetry;apply R.
Qed.
Lemma same_leaf L g h : same_shape L g h -> leaf L g=leaf L h.
Proof.
  intros [f T]. destruct (attained L g) as [x G],(attained L h) as [y H].
  destruct (proj2 (proj1 T) y) as [j <-].
  assert (V:mu L g<=mu L h).
  { rewrite <-H. change (mu L g<=deg L h (f j)). rewrite (at_degree _ _ _ _ _ T j). apply low. }
  assert (W:mu L h<=mu L g).
  { rewrite <-G,<- (at_degree _ _ _ _ _ T x). apply low. }
  unfold leaf;now rewrite (Nat.le_antisymm _ _ V W).
Qed.
Lemma equal_from_shapes D L E g h f t :
   layout D L E g f -> layout D L E h t ->
   0<length (names D) -> same_shape L g h.
Proof.
  intros [F G] [[I V] H] A.
  destruct (reverse_link _ _ _ F A) as [u [X Y]].
  exists (fun x=>t (u x)). split.
  - split.
    + intros a b U;apply I in U. rewrite <- (Y a),<- (Y b),U;reflexivity.
    + intro w;destruct (V w) as [i <-];exists (f i);now rewrite X.
  - intros a b. rewrite H,<-G,!Y;reflexivity.
Qed.
Lemma invert L g h : same_shape L g h -> same_shape L h g.
Proof.
  intros [f T]. apply (equal_from_shapes L L (adj L g) h g f (fun x=>x) T).
  - split;[split;[auto|eauto]|easy].
  - pose proof (big L g);lia.
Qed.
Lemma switch_shape D L E f g h : layout D L E g f -> same_shape L g h ->
    exists t,layout D L E h t.
Proof.
  intros [[A B] C] [p [[I V] H]]. exists (fun i=>p (f i)).
  split;[|intros;now rewrite H,C]. split.
  - intros i j U;apply A,I,U.
  - intro x;destruct (V x) as [y <-],(B y) as [u <-];now exists u.
Qed.

Lemma correct_leaf L : valid L (leaf L).
Proof. split;[apply leaf_sufficient;lia|apply same_leaf]. Qed.

Lemma twice_filter {X:Type} (p q:X->bool) xs :
  filter q (filter p xs)=filter (fun x=>p x && q x) xs.
Proof.
  induction xs as [|x xs I];[reflexivity|]. cbn;destruct (p x);cbn;[destruct (q x)|];now rewrite I.
Qed.
Lemma test_pull D L E g f : layout D L E g f ->
    forall i d,test L (near L g) (f i) d=test D (neighbours D E) i d.
Proof.
  intros T i d.
  assert (J:forall x,touches L (near L g) d (f x)=touches D (neighbours D E) d x).
  { intro x;apply eq_true_iff_eq;rewrite touch. unfold touches.
    rewrite existsb_exists. split.
    - intros [y [U V0]]. destruct (proj2 (proj1 T) y) as [j <-].
      rewrite (proj2 T) in U. rewrite (at_degree _ _ _ _ _ T) in V0.
      exists j. split;[apply filter_In;split;[apply every|assumption]|now apply Nat.eqb_eq].
    - intros [j [U V0]]. apply filter_In in U as [_ U];apply Nat.eqb_eq in V0.
      exists (f j). rewrite (proj2 T),(at_degree _ _ _ _ _ T);auto. }
  unfold test. apply f_equal2;[|reflexivity].
  unfold near at 2. unfold neighbours at 1 3. rewrite !twice_filter.
  symmetry. apply (filter_size D L f _ _ (proj1 T)).
  intro j;rewrite (proj2 T),J;reflexivity.
Qed.

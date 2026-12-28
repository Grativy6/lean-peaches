From Stdlib Require Import Arith Lia Bool.
Require Import TwoCovers ThreeCovers Tally Sales Cost Pairs.
Definition stop h i:=2*(i*h).
Definition block h i:Mask:=fun j=>(stop h i<?j)&&(j<=?stop h (S i)).
Definition pool h i:Mask:=fun j=>(j=?0)||block h i j.
Definition photos h d:Album:=fun i j=>(j<=?stop h d)&&negb (block h i j).
Definition upto a:Mask:=fun j=>j<=?a.
Lemma stepStop h i : stop h (S i)=stop h i+2*h.
Proof. unfold stop;nia. Qed.
Lemma ordered h i j : i<=j -> stop h i<=stop h j.
Proof. unfold stop;nia. Qed.
Lemma block_iff h i j : block h i j=true <-> stop h i<j<=stop h (S i).
Proof. unfold block. rewrite andb_true_iff,Nat.ltb_lt,Nat.leb_le;tauto. Qed.
Lemma together m h i : paired m (pool h i).
Proof.
 intros j _. apply eq_true_iff_eq. unfold pool. rewrite !orb_true_iff,!Nat.eqb_eq,!block_iff.
 unfold stop;lia.
Qed.
Lemma width_block h i m : stop h (S i)<m -> Width m (block h i)=2*h.
Proof.
 intro M. pose proof (stepStop h i).
 assert (E:Width m (upto (stop h i))+Width m (block h i)=Width m (upto (stop h (S i)))).
 { unfold Width. fold sum. rewrite <-sum_add. apply equal. intros j _.
   unfold upto,block,asN. destruct (Nat.leb_spec j (stop h i)),(Nat.ltb_spec (stop h i) j),
    (Nat.leb_spec j (stop h (S i)));cbn [andb];lia. }
 unfold upto in E. rewrite !width_prefix in E;lia.
Qed.
Lemma width_pool h i m : stop h (S i)<m -> Width m (pool h i)=2*h+1.
Proof.
 intro M. assert (E:Width m (pool h i)=Width m (block h i)+Width m (upto 0)).
 { unfold Width. fold sum. rewrite <-sum_add. apply equal. intros j _.
   unfold pool,upto. destruct (Nat.eqb_spec j 0).
   - subst j. unfold block. destruct (Nat.ltb_spec (stop h i) 0);[lia|reflexivity].
   - destruct (Nat.leb_spec j 0);[lia|]. destruct (block h i j);reflexivity. }
 unfold upto in E. rewrite width_prefix,(width_block _ _ m M) in E. lia.
Qed.
Lemma width_photo h d i m : i<d -> stop h d<m -> Width m (photos h d i)+2*h=stop h d+1.
Proof.
 intros I M. pose proof (ordered h _ _ I) as U.
 assert (E:Width m (photos h d i)+Width m (block h i)=Width m (upto (stop h d))).
 { unfold Width. fold sum. rewrite <-sum_add. apply equal. intros j _.
   unfold photos,upto. destruct (block h i j) eqn:F.
   - apply block_iff in F. rewrite (proj2 (Nat.leb_le j (stop h d)) ltac:(lia));reflexivity.
   - destruct (j<=?stop h d);reflexivity. }
 unfold upto in E. rewrite width_prefix,(width_block h i m ltac:(lia)) in E. lia.
Qed.
Lemma unique_block h i t j : block h i j=true -> block h t j=true -> i=t.
Proof.
 rewrite !block_iff. intros. destruct (Nat.lt_trichotomy i t) as [L|[L|L]];
 [pose proof (ordered h _ _ L)| |pose proof (ordered h _ _ L)];lia.
Qed.
Lemma hidden h d i j : i<d -> pool h i j=true -> Keep d (photos h d) i j=true.
Proof.
 intros I X. apply keep_iff. intros t T K. unfold pool in X.
 unfold photos. rewrite andb_true_iff,Nat.leb_le,negb_true_iff.
 rewrite orb_true_iff,Nat.eqb_eq in X. destruct X as [Z|A].
 - subst j. split;[lia|]. unfold block. destruct (Nat.ltb_spec (stop h t) 0);[lia|auto].
 - destruct (block h t j) eqn:Y.
   + exfalso. exact (K (unique_block _ _ _ _ Y A)).
   + apply block_iff in A. pose proof (ordered h _ _ I);lia.
Qed.
Lemma covers_all h d j : 0<h -> 0<j -> j<=stop h d ->
 exists i,i<d /\ block h i j=true.
Proof.
 intros H J U. unfold stop in U.
 exists ((j-1)/(2*h)). split.
 - apply Nat.Div0.div_lt_upper_bound;nia.
 - apply block_iff. unfold stop.
   pose proof (Nat.div_mod (j-1) (2*h) ltac:(lia)).
   pose proof (Nat.mod_upper_bound (j-1) (2*h) ltac:(lia)). nia.
Qed.
Theorem unique_fault h d m : 0<h -> 0<d -> stop h d<m -> sole m d 0 (photos h d).
Proof.
 intros H D M. split;[lia|]. intros j _. rewrite all_iff. split.
 - intro F. destruct (Nat.eq_dec j 0);[auto|].
   pose proof (F 0 D) as X. unfold photos in X. rewrite andb_true_iff,Nat.leb_le in X.
   destruct (covers_all h d j H ltac:(lia) (proj1 X)) as [i [I B]].
   specialize (F i I). unfold photos in F. rewrite B,andb_false_r in F. discriminate.
 - intros -> i _. unfold photos,block. destruct (Nat.ltb_spec (stop h i) 0);[lia|reflexivity].
Qed.
Theorem plan e s h d m : 0<h -> 0<d -> stop h d<m -> leaks e m d h s 0 (photos h d).
Proof.
 intros H D M. split;[now apply unique_fault|].
 intros i I. pose proof (ordered h _ _ I).
 assert (W:Width (stop h d+1) (pool h i)=2*h+1) by (apply width_pool;lia).
 assert (T:strong m h s 0 (Keep d (photos h d) i)).
 { apply (give (d*h) h m (pool h i) _ s eq_refl (together _ _ _) W).
   - unfold stop in M;lia.
   - intros j _ X. exact (hidden _ _ _ _ I X). }
 destruct e; [exact T|exact (proj1 T)].
Qed.
Theorem sharp e m d h s b : 0<d -> 0<h ->
 (can e m d h s b <-> 1+d*(2*h)<=m /\ 1+d*(2*h)<=b+2*h).
Proof.
 intros D H. split.
 - intros [a [f [L B]]]. destruct (limits _ _ _ _ _ _ _ L) as [P Q]. split;[exact P|].
   specialize (Q 0 D). specialize (B 0 D). unfold atMost,Num in B. lia.
 - intros [A B]. assert (M:stop h d<m) by (unfold stop;nia).
   exists 0,(photos h d). split;[now apply plan|].
   intros i I. unfold below in I. unfold atMost.
   pose proof (width_photo _ _ _ _ I M). unfold stop in *. nia.
Qed.

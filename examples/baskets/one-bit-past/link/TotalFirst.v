From Stdlib Require Import Arith Lia Bool.
Require Import RunNames LineItems.

Fixpoint addUp (v:View) (n:nat) :=
  match n with 0 => 0 | S i => addUp v i+v i end.

Fixpoint bits (n:nat) :=
  match n with
  | 0 => 0
  | S x => let k := bits x in if S x <=? power k then k else S k
  end.

Definition minus (a b:nat) := a-b.
Definition times (a b:nat) := a*b.
Definition larger (a b:nat) := Nat.max a b.
Definition quotient (a b:nat) := a/b.
Definition residue (a b:nat) := a mod b.
Definition under (a b:nat) := a <? b.

Fixpoint high (v:View) (n:nat) :=
  match n with 0 => 0 | S i => Nat.max (high v i) (v i) end.

Definition Positive : nat -> View -> Prop :=
fun n c => allN (fun i => implies (ltN i n) (ltN zero (c i)))
.

Definition Flat : nat -> View -> nat :=
fun n c => addUp c n
.

Definition Least : nat -> View -> View -> View :=
fun b c t i => larger (bits (c i)) (minus b (t i))
.

Definition Space : nat -> View -> nat :=
fun n w => addUp (fun i => power (w i)) n
.

Definition Bill : nat -> nat -> View -> View -> nat :=
fun n b c t => Space n (Least b c t)
.

Definition First : View -> nat -> nat -> bool :=
fun w j i => orB (under (w i) (w j)) (andB (sameN (w i) (w j)) (under j i))
.

Definition Place : nat -> View -> View :=
fun n w i => addUp (fun j => choose (First w j i) (power (minus (w j) (w i))) zero) n
.

Definition Start : View -> View -> View :=
fun w p i => times (p i) (power (w i))
.

Definition Word : View -> View -> nat -> nat -> nat :=
fun w p i x => addN (Start w p i) x
.

Definition Head : View -> nat -> nat -> nat :=
fun w i x => quotient x (power (w i))
.

Definition Tail : View -> nat -> nat -> nat :=
fun w i x => residue x (power (w i))
.

Definition Free : nat -> nat -> View -> View -> Prop :=
fun n x w a => both
  (allN (fun i => implies (ltN i n) (leN (addN (a i) (power (w i))) x)))
  (allN (fun i => allN (fun j => implies (ltN i n) (implies (ltN j n)
    (implies (neN i j) (either (leN (addN (a i) (power (w i))) (a j))
      (leN (addN (a j) (power (w j))) (a i))))))))
.

Definition Stops : nat -> nat -> View -> View -> Prop :=
fun n b w p => allN (fun x => allN (fun i => allN (fun j =>
  implies (ltN x (power b)) (implies (ltN i n) (implies (ltN j n)
  (implies (eqN (Head w i x) (p i)) (implies (eqN (Head w j x) (p j))
    (eqN i j))))))))
.

Definition Code : nat -> nat -> View -> View -> View -> View -> Prop :=
fun n b c t w p => both (Positive n c) (both
  (allN (fun i => implies (ltN i n)
    (both (leN (w i) b) (both (leN (minus b (w i)) (t i))
      (both (ltN (p i) (power (minus b (w i)))) (CanLabel (c i) (power (w i))))))))
  (Stops n b w p))
.

Definition Possible : nat -> nat -> View -> View -> Prop :=
fun n b c t => someMap (fun w => someMap (fun p => Code n b c t w p))
.

Definition Plan : nat -> nat -> View -> View -> Prop :=
fun n b c t => Code n b c t (Least b c t) (Place n (Least b c t))
.

Definition Late : nat -> View :=
fun b _ => b
.

Definition Rounded : nat -> View -> nat :=
fun n c => Space n (fun i => bits (c i))
.

Definition Pay : nat -> nat -> View -> View -> Prop :=
fun n b c t => both (Possible n b c t)
  (allN (fun j => implies (ltN j b) (deny (Possible n j c t))))
.

Definition Cutoff : nat -> View -> View -> nat :=
fun n c t => high (fun i => addN (bits (c i)) (t i)) n
.

Definition Ever : nat -> View -> View -> Prop :=
fun n c t => someN (fun b => Possible n b c t)
.

Definition BitsLaw : Prop :=
allN (fun m => allN (fun k =>
  iffP (leN (bits m) k) (leN m (power k))))
.

Definition HeadLaw : Prop :=
allMap (fun w => allMap (fun p => allN (fun i => allN (fun x =>
  iffP (eqN (Head w i x) (p i))
    (both (leN (Start w p i) x) (ltN x (addN (Start w p i) (power (w i)))))))))
.

Definition VolumeLaw : Prop :=
allN (fun n => allN (fun x => allMap (fun w => allMap (fun a =>
  implies (Free n x w a) (leN (Space n w) x)))))
.

Definition PlaceLaw : Prop :=
allN (fun n => allMap (fun w =>
  Free n (Space n w) w (Start w (Place n w))))
.

Definition BlockLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun w => allMap (fun p =>
  iffP (Code n b c t w p)
    (both (Positive n c) (both (allN (fun i => implies (ltN i n) (leN (Least b c t i) (w i))))
      (Free n (power b) w (Start w p))))))))))
.

Definition NecessaryLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun w => allMap (fun p =>
  implies (Code n b c t w p) (leN (Bill n b c t) (power b))))))))
.

Definition ConstructionLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t =>
  iffP (Plan n b c t)
    (both (Positive n c) (leN (Bill n b c t) (power b)))))))
.

Definition ExactLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t =>
  iffP (Possible n b c t)
    (both (Positive n c) (leN (Bill n b c t) (power b)))))))
.

Definition WordLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun w => allMap (fun p => allN (fun i => allN (fun x =>
  implies (Code n b c t w p) (implies (ltN i n) (implies (ltN x (c i))
    (both (ltN (Word w p i x) (power b)) (both
      (eqN (Head w i (Word w p i x)) (p i))
      (eqN (Tail w i (Word w p i x)) x)))))))))))))
.

Definition StopLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun w => allMap (fun p => allN (fun i => allN (fun j => allN (fun x =>
  implies (Code n b c t w p) (implies (ltN i n) (implies (ltN j n)
    (implies (ltN x (c i)) (iffP (eqN (Head w j (Word w p i x)) (p j)) (eqN i j))))))))))))))
.

Definition SameLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun w => allMap (fun p => allN (fun i => allN (fun x => allN (fun y =>
  implies (Code n b c t w p) (implies (ltN i n) (implies (ltN x (c i)) (implies (ltN y (c i))
    (eqN (Head w i (Word w p i x)) (Head w i (Word w p i y)))))))))))))))
.

Definition ReadLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun w => allMap (fun p => allN (fun i => allN (fun j => allN (fun x => allN (fun y =>
  implies (Code n b c t w p) (implies (ltN i n) (implies (ltN j n)
    (implies (ltN x (c i)) (implies (ltN y (c j)) (implies
      (eqN (Word w p i x) (Word w p j y)) (both (eqN i j) (eqN x y)))))))))))))))))
.

Definition LaterLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun r =>
  implies (Possible n b c t)
    (implies (allN (fun i => implies (ltN i n) (leN (t i) (r i)))) (Possible n b c r)))))))
.

Definition LongerLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t =>
  implies (Possible n b c t) (Possible n (successor b) c t)))))
.

Definition MinimumLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t =>
  iffP (Pay n (successor b) c t)
    (both (Possible n (successor b) c t) (ltN (power b) (Bill n b c t)))))))
.

Definition LateLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c =>
  iffP (Possible n b c (Late b))
    (both (Positive n c) (leN (Rounded n c) (power b))))))
.

Definition SlackLaw : Prop :=
allN (fun n => allMap (fun c =>
  implies (Positive n c) (both (leN (Flat n c) (Rounded n c))
    (leN (Rounded n c) (addN (Flat n c) (Flat n c))))))
.

Definition OneMoreLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c =>
  implies (Positive n c) (implies (leN (Flat n c) (power b))
    (Possible n (successor b) c (Late (successor b)))))))
.

Definition DoubleLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t =>
  implies (leN (Cutoff n c t) b)
    (eqN (Bill n (successor b) c t) (addN (Bill n b c t) (Bill n b c t)))))))
.

Definition StopSearchLaw : Prop :=
allN (fun n => allMap (fun c => allMap (fun t =>
  iffP (Ever n c t) (Possible n (Cutoff n c t) c t))))
.

Definition NeverLaw : Prop :=
allN (fun n => allMap (fun c => allMap (fun t =>
  implies (Positive n c) (iffP (deny (Ever n c t))
    (ltN (power (Cutoff n c t)) (Bill n (Cutoff n c t) c t))))))
.

Definition EarlyLaw : Prop :=
allN (fun n => allMap (fun c => allMap (fun t =>
  implies (Positive n c) (iffP (Ever n c t) (Ever n (fun _ => one) t)))))
.



Lemma power_pos x : 0<power x.
Proof.
  unfold power. pose proof (Nat.pow_nonzero 2 x (ltac:(lia))). lia.
Qed.

Lemma power_step x : power (S x)=power x+power x.
Proof. unfold power. rewrite Nat.pow_succ_r by lia. lia. Qed.

Lemma power_le x y : power x<=power y <-> x<=y.
Proof. unfold power. symmetry. apply Nat.pow_le_mono_r_iff. lia. Qed.

Lemma power_block x b (h:x<=b) : power (b-x)*power x=power b.
Proof. unfold power. rewrite <- Nat.pow_add_r,Nat.sub_add by lia. reflexivity. Qed.

Theorem bits_law : BitsLaw.
Proof.
  intros m k. unfold iffP,leN. revert k.
  induction m as [|m ih];intro k.
  - change (0<=k <-> 0<=power k). lia.
  - pose proof (proj1 (ih _) (Nat.le_refl _)) as w.
    pose proof (power_step (bits m)).
    cbn [bits]. destruct (S m<=?power (bits m)) eqn:cmp.
    + apply Nat.leb_le in cmp. split.
      * intro h. apply (proj2 (power_le _ _)) in h. lia.
      * intro h. apply (proj2 (ih _)). lia.
    + apply Nat.leb_gt in cmp. split.
      * intro h. apply (proj2 (power_le _ _)) in h. pose proof (power_pos (bits m)). lia.
      * intro h. destruct (le_dec (S (bits m)) k);[assumption|].
        pose proof (proj2 (power_le k (bits m)) (ltac:(lia))). lia.
Qed.

Theorem head_law : HeadLaw.
Proof.
  intros w p i x. unfold iffP,Head,quotient,Start,times,both,leN,ltN,eqN,addN.
  pose proof (power_pos (w i)). split.
  - intro h. pose proof (Nat.div_mod x (power (w i)) (ltac:(lia))) as a.
    pose proof (Nat.mod_upper_bound x (power (w i)) (ltac:(lia))) as r.
    rewrite h,Nat.mul_comm in a. lia.
  - intros [l u]. symmetry. apply (Nat.div_unique _ _ _ (x-p i*power (w i)));nia.
Qed.

Lemma sum_step (f:View) n : addUp f (S n)=addUp f n+f n.
Proof. reflexivity. Qed.

Lemma space_step (w:View) n : Space (S n) w=Space n w+power (w n).
Proof. reflexivity. Qed.

Lemma gap_remove n x w a (p:Free (S n) x w a) :
  exists v,Free n (x-power (w n)) w v.
Proof.
  set (v:=fun i => if a i <? a n then a i else a i-power (w n)).
  unfold Free,both,allN,implies,ltN,leN,neN,either,addN in p |- *.
  destruct p as [bound sep].
  pose proof (bound n (Nat.lt_succ_diag_r _)).
  assert (h:forall i,i<n ->
      (a i+power (w i)<=a n /\ v i=a i) \/
      (a n+power (w n)<=a i /\ v i+power (w n)=a i)).
  { intros i hi. pose proof (sep i n (ltac:(lia)) (ltac:(lia)) (ltac:(lia))).
    pose proof (power_pos (w i)). unfold v.
    destruct (a i <? a n) eqn:e;[apply Nat.ltb_lt in e|apply Nat.ltb_ge in e];lia. }
  exists v. split.
  - intros i hi. specialize (bound i (ltac:(lia))). specialize (h i hi). lia.
  - intros i j hi hj ne. specialize (sep i j (ltac:(lia)) (ltac:(lia)) ne).
    pose proof (h i hi). pose proof (h j hj). lia.
Qed.

Theorem volume_law : VolumeLaw.
Proof.
  intros n x w a p. unfold leN. revert x a p. induction n as [|n ih];intros x a p.
  - apply Nat.le_0_l.
  - destruct (gap_remove _ _ _ _ p) as [v g]. specialize (ih _ _ g).
    assert (b:a n+power (w n)<=x) by exact (proj1 p n (Nat.lt_succ_diag_r _)).
    rewrite space_step. lia.
Qed.

Lemma sum_le (v u:View) n (h:forall j,j<n -> v j<=u j) :
    addUp v n<=addUp u n.
Proof.
  induction n as [|n ih];[reflexivity|]. rewrite !sum_step.
  apply Nat.add_le_mono;[apply ih;intros;apply h;lia|apply h;lia].
Qed.

Lemma sum_gain (v u:View) n i k
    (hi:i<n) (h:forall j,j<n -> v j<=u j) (extra:v i+k<=u i) :
    addUp v n+k<=addUp u n.
Proof.
  induction n as [|n ih];[lia|]. rewrite !sum_step.
  assert (z:forall j,j<n -> v j<=u j) by (intros;apply h;lia).
  destruct (Nat.eq_dec i n) as [->|l].
  - pose proof (sum_le _ _ _ z). lia.
  - specialize (ih (ltac:(lia)) z). specialize (h n (ltac:(lia))). lia.
Qed.

Lemma before_iff w j i : First w j i=true <-> w i<w j \/ w i=w j /\ j<i.
Proof.
  unfold First,under,orB,andB,sameN. rewrite orb_true_iff,andb_true_iff,Nat.eqb_eq,!Nat.ltb_lt.
  reflexivity.
Qed.

Lemma start_sum n w i :
    Start w (Place n w) i=addUp (fun j => choose (First w j i) (power (w j)) zero) n.
Proof.
  unfold Start,Place,times. induction n as [|n ih];[reflexivity|].
  rewrite !sum_step,Nat.mul_add_distr_r,ih.
  destruct (First w n i) eqn:e.
  - apply before_iff in e. unfold choose,minus. rewrite power_block by lia. reflexivity.
  - unfold choose,zero. reflexivity.
Qed.

Theorem place_law : PlaceLaw.
Proof.
  intros n w.
  assert (between:forall i j,i<n -> First w i j=true ->
      Start w (Place n w) i+power (w i)<=Start w (Place n w) j).
  { intros i j hi h. rewrite !start_sum. eapply sum_gain;[exact hi| |].
    - intros k hk. pose proof (proj1 (before_iff _ _ _) h).
      destruct (First w k i) eqn:test;[|apply Nat.le_0_l].
      apply before_iff in test.
      assert (z:First w k j=true) by (apply before_iff;lia).
      rewrite z. reflexivity.
    - assert (no:First w i i=false).
      { destruct (First w i i) eqn:z;[apply before_iff in z;lia|reflexivity]. }
      rewrite no,h. reflexivity. }
  unfold Free,both,allN,implies,ltN,leN,addN,neN,either. split.
  - intros i hi. rewrite start_sum. unfold Space. eapply sum_gain;[exact hi| |].
    + intros k hk. unfold choose,zero. destruct (First w k i);lia.
    + destruct (First w i i) eqn:z;[apply before_iff in z;lia|reflexivity].
  - intros i j hi hj ne. destruct (First w i j) eqn:e.
    + left. apply between;assumption.
    + right. apply between;[exact hj|]. apply before_iff.
      assert (k:~First w i j=true) by congruence. rewrite before_iff in k. lia.
Qed.

Lemma prefix_bound p w b :
    p*power w+power w<=power b <-> w<=b /\ p<power (b-w).
Proof.
  pose proof (power_pos w).
  split.
  - intro h. assert (l:w<=b) by (apply power_le;lia).
    pose proof (power_block _ _ l). split;[exact l|nia].
  - intros [l u]. pose proof (power_block _ _ l). nia.
Qed.

Lemma disjoint n b w p
    (lim:forall i,i<n -> Start w p i+power (w i)<=power b) :
    Stops n b w p <-> Free n (power b) w (Start w p).
Proof.
  unfold Stops,Free,both,allN,implies,ltN,leN,eqN,neN,addN,either. split.
  - intro h. split;[exact lim|]. intros i j hi hj ne.
    pose proof (lim i hi). pose proof (lim j hj).
    pose proof (power_pos (w i)). pose proof (power_pos (w j)).
    destruct (le_dec (Start w p i+power (w i)) (Start w p j));[left;assumption|]. right.
    destruct (le_dec (Start w p j+power (w j)) (Start w p i));[assumption|].
    set (x:=Nat.max (Start w p i) (Start w p j)).
    assert (ti:Head w i x=p i).
    { apply (proj2 (head_law w p i x)). unfold both,leN,ltN,addN,x. lia. }
    assert (tj:Head w j x=p j).
    { apply (proj2 (head_law w p j x)). unfold both,leN,ltN,addN,x. lia. }
    exfalso. exact (ne (h x i j (ltac:(unfold x;lia)) hi hj ti tj)).
  - intros [_ s] x i j _ hi hj e f. destruct (Nat.eq_dec i j);[assumption|].
    specialize (s i j hi hj (ltac:(lia))).
    pose proof (proj1 (head_law w p i x) e) as t. pose proof (proj1 (head_law w p j x) f) as u.
    unfold both,leN,ltN,addN in t,u. lia.
Qed.

Theorem block_law : BlockLaw.
Proof.
  intros n b c t w p.
  assert (bounds:forall i, Start w p i + power (w i) <= power b <->
          w i<=b /\ p i<power (b-w i)) by (intro;apply prefix_bound).
  split.
  - intros [pos [y s]].
    assert (lim:forall i,i<n -> Start w p i+power (w i)<=power b).
    { intros i hi. apply (proj2 (bounds i)). destruct (y i hi) as [l [_ [r _]]]. exact (conj l r). }
    split;[exact pos|]. split;[|exact (proj1 (disjoint _ _ _ _ lim) s)].
    intros i hi. destruct (y i hi) as [_ [time [_ tag]]].
    pose proof (proj2 (bits_law (c i) (w i)) (proj1 (RunNames.bits_law _ _) tag)) as k.
    unfold Least,leN,minus,larger in *. lia.
  - intros [pos [u s]].
    assert (lim:forall i,i<n -> Start w p i+power (w i)<=power b) by exact (proj1 s).
    split;[exact pos|]. split;[|exact (proj2 (disjoint _ _ _ _ lim) s)].
    intros i hi. destruct (proj1 (bounds i) (lim i hi)) as [r z].
    specialize (u i hi). unfold leN,Least,minus,larger in u.
    split;[exact r|]. split;[unfold leN,minus;lia|]. split;[exact z|].
    apply (proj2 (RunNames.bits_law _ _)). apply (proj1 (bits_law _ _)).
    unfold leN. lia.
Qed.

Theorem necessary_law : NecessaryLaw.
Proof.
  intros n b c t w p h. destruct (proj1 (block_law _ _ _ _ _ _) h) as [_ [l s]].
  eapply Nat.le_trans;[|exact (volume_law _ _ _ _ s)].
  unfold Bill,Space. apply sum_le. intros i hi. apply power_le. exact (l i hi).
Qed.

Theorem construction_law : ConstructionLaw.
Proof.
  intros n b c t. split.
  - intro h. exact (conj (proj1 h) (necessary_law _ _ _ _ _ _ h)).
  - intros [pos r]. pose proof (place_law n (Least b c t)) as f.
    apply (proj2 (block_law _ _ _ _ _ _)). split;[exact pos|]. split;[intros i hi;apply Nat.le_refl|].
    split;[|exact (proj2 f)]. intros i hi. exact (Nat.le_trans _ _ _ (proj1 f i hi) r).
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros n b c t. split.
  - intros [w [p h]]. exact (conj (proj1 h) (necessary_law _ _ _ _ _ _ h)).
  - intro h. exists (Least b c t),(Place n (Least b c t)).
    exact (proj2 (construction_law n b c t) h).
Qed.

Theorem word_law : WordLaw.
Proof.
  intros n b c t w p i x h hi hx.
  assert (fit:c i<=power (w i)) by exact (proj1 (RunNames.bits_law _ _) (proj2 (proj2 (proj2 (proj1 (proj2 h) i hi))))).
  assert (room:Start w p i+power (w i)<=power b)
    by exact (proj1 (proj2 (proj2 (proj1 (block_law _ _ _ _ _ _) h))) i hi).
  unfold ltN in hx.
  assert (e:Head w i (Word w p i x)=p i).
  { apply (proj2 (head_law _ _ _ _)). unfold both,Word,leN,addN,ltN. lia. }
  split;[unfold Word,ltN,addN;lia|]. split;[exact e|].
  pose proof (power_pos (w i)).
  pose proof (Nat.div_mod (Word w p i x) (power (w i)) (ltac:(lia))) as q.
  unfold Head,quotient in e. rewrite e,Nat.mul_comm in q.
  unfold Tail,residue,eqN. change (Start w p i+x=Start w p i+Word w p i x mod power (w i)) in q.
  lia.
Qed.

Theorem stop_law : StopLaw.
Proof.
  intros n b c t w p i j x h hi hj hx.
  destruct (word_law _ _ _ _ _ _ i x h hi hx) as [l [u _]].
  split;[intro v;exact (proj2 (proj2 h) _ i j l hi hj u v)|].
  unfold eqN. intros ->. exact u.
Qed.

Theorem same_law : SameLaw.
Proof.
  intros n b c t w p i x y h hi hx hy.
  exact (eq_trans (proj1 (proj2 (word_law _ _ _ _ _ _ i x h hi hx)))
    (eq_sym (proj1 (proj2 (word_law _ _ _ _ _ _ i y h hi hy))))).
Qed.

Theorem read_law : ReadLaw.
Proof.
  intros n b c t w p i j x y h hi hj hx hy e. unfold eqN in e.
  assert (ij:i=j).
  { apply (proj1 (stop_law _ _ _ _ _ _ i j x h hi hj hx)).
    rewrite e. exact (proj1 (proj2 (word_law _ _ _ _ _ _ j y h hj hy))). }
  subst j. unfold Word,addN in e. split;[reflexivity|]. unfold eqN. lia.
Qed.

Theorem later_law : LaterLaw.
Proof.
  intros n b c t r h l.
  destruct (proj1 (exact_law n b c t) h) as [p u].
  apply (proj2 (exact_law n b c r)). split;[exact p|].
  eapply Nat.le_trans;[|exact u]. unfold Bill,Space. apply sum_le.
  intros j hj. apply power_le. specialize (l j hj). unfold leN,Least,larger,minus in *. lia.
Qed.

Lemma sum_twice (a c:View) n
    (h:forall i,i<n -> a i<=c i+c i) : addUp a n<=addUp c n+addUp c n.
Proof.
  induction n as [|n ih];[reflexivity|].
  assert (r:forall i,i<n -> a i<=c i+c i) by (intros;apply h;lia).
  specialize (ih r). specialize (h n (ltac:(lia))). rewrite !sum_step. lia.
Qed.

Theorem longer_law : LongerLaw.
Proof.
  intros n b c t h. destruct (proj1 (exact_law n b c t) h) as [p u].
  apply (proj2 (exact_law _ _ _ _)). split;[exact p|]. unfold successor,leN.
  rewrite power_step. eapply Nat.le_trans;[|exact (Nat.add_le_mono _ _ _ _ u u)].
  unfold Bill,Space. apply sum_twice. intros i hi. rewrite <- power_step.
  apply power_le. unfold Least,larger,minus. lia.
Qed.

Lemma enlarge n b k c t (h:Possible n b c t) (p:b<=k) : Possible n k c t.
Proof.
  induction p as [|j p ih];[exact h|exact (longer_law _ _ _ _ ih)].
Qed.

Theorem minimum_law : MinimumLaw.
Proof.
  intros n b c t. split.
  - intros [p h]. pose proof (proj1 (proj1 (exact_law _ _ _ _) p)) as pos.
    split;[exact p|]. destruct (le_dec (Bill n b c t) (power b)) as [l|l].
    + exfalso. exact (h b (Nat.lt_succ_diag_r _) (proj2 (exact_law _ _ _ _) (conj pos l))).
    + unfold ltN. lia.
  - intros [p h]. split;[exact p|]. intros j hj q.
    pose proof (enlarge n j b c t q (proj1 (Nat.lt_succ_r _ _) hj)) as low.
    pose proof (proj2 (proj1 (exact_law _ _ _ _) low)). unfold ltN,leN in *. lia.
Qed.

Theorem late_law : LateLaw.
Proof.
  intros n b c. pose proof (exact_law n b c (Late b)) as t.
  assert (w:forall i,Least b c (Late b) i=bits (c i)).
  { intro i. unfold Least,Late,larger,minus. lia. }
  assert (e:Bill n b c (Late b)=Rounded n c).
  { unfold Bill,Rounded,Space. apply Nat.le_antisymm;apply sum_le;intros;rewrite w;lia. }
  cbv beta in t. rewrite e in t. exact t.
Qed.

Lemma round_ok m (p:0<m) : power (bits m)<=m+m.
Proof.
  destruct (bits m) as [|k] eqn:e.
  - change (1<=m+m). lia.
  - assert (u:~m<=power k).
    { intro v. pose proof (proj2 (bits_law m k) v). unfold leN in *. lia. }
    rewrite power_step. lia.
Qed.

Theorem slack_law : SlackLaw.
Proof.
  intros n c p. unfold leN,both,Flat,Rounded,Space. split.
  - apply sum_le. intros i hi. exact (proj1 (bits_law _ _) (Nat.le_refl _)).
  - apply sum_twice. intros i hi. exact (round_ok _ (p i hi)).
Qed.

Theorem one_more_law : OneMoreLaw.
Proof.
  intros n b c p h. apply (proj2 (late_law _ _ _)). split;[exact p|].
  pose proof (proj2 (slack_law _ _ p)) as w. unfold leN,addN,successor in *.
  rewrite power_step. lia.
Qed.

Lemma high_le n (v:View) i (hi:i<n) : v i<=high v n.
Proof.
  induction n as [|m ih];[lia|]. cbn [high].
  destruct (Nat.eq_dec i m) as [->|e];[lia|]. specialize (ih (ltac:(lia))). lia.
Qed.

Lemma cutoff_bound n b c t (h:Cutoff n c t<=b) i (hi:i<n) : bits (c i)+t i<=b.
Proof. exact (Nat.le_trans _ _ _ (high_le n (fun j => bits (c j)+t j) i hi) h). Qed.

Lemma double_sum n (a c:View)
    (h:forall i,i<n -> a i=c i+c i) : addUp a n=addUp c n+addUp c n.
Proof.
  induction n as [|n ih];[reflexivity|].
  assert (v:forall i,i<n -> a i=c i+c i) by (intros;apply h;lia).
  specialize (ih v). specialize (h n (ltac:(lia))). rewrite !sum_step. lia.
Qed.

Theorem double_law : DoubleLaw.
Proof.
  intros n b c t h. unfold eqN,Bill,Space,addN,successor. apply double_sum.
  intros i hi. pose proof (cutoff_bound n b c t h i hi).
  assert (e:Least (S b) c t i=S (Least b c t i)) by (unfold Least,larger,minus;lia).
  rewrite e,power_step. reflexivity.
Qed.

Lemma trim n m k c t (h:Possible n k c t) (l:Cutoff n c t<=m) (u:m<=k) :
    Possible n m c t.
Proof.
  induction u as [|k u ih];[exact h|]. apply ih.
  destruct (proj1 (exact_law _ _ _ _) h) as [p x].
  apply (proj2 (exact_law _ _ _ _)). split;[exact p|].
  pose proof (double_law n k c t (Nat.le_trans _ _ _ l u)) as e.
  unfold eqN,successor,addN in e. unfold leN in x |- *. rewrite e,power_step in x. lia.
Qed.

Lemma at_budget n b c t (h:Ever n c t) (l:Cutoff n c t<=b) : Possible n b c t.
Proof.
  destruct h as [k f]. destruct (le_dec k b) as [l0|ne].
  - exact (enlarge _ _ _ _ _ f l0).
  - exact (trim _ _ _ _ _ f l (ltac:(lia))).
Qed.

Theorem stop_search_law : StopSearchLaw.
Proof.
  intros n c t. split;[intro h;exact (at_budget _ _ _ _ h (Nat.le_refl _))|].
  intro h. exists (Cutoff n c t). exact h.
Qed.

Theorem never_law : NeverLaw.
Proof.
  intros n c t pos.
  pose proof (stop_search_law n c t) as u. pose proof (exact_law n (Cutoff n c t) c t) as v.
  unfold iffP,deny,ltN. cbv beta in u,v. unfold iffP,both,leN in u,v. rewrite u,v. tauto || intuition lia.
Qed.

Theorem early_law : EarlyLaw.
Proof.
  intros n c t pos. set (s:=fun _:nat => 1).
  set (b:=Nat.max (Cutoff n c t) (Cutoff n s t)).
  assert (h:Cutoff n c t<=b) by (unfold b;lia).
  assert (k:Cutoff n s t<=b) by (unfold b;lia).
  assert (e:Bill n b c t=Bill n b s t).
  { assert (w:forall i,i<n -> Least b c t i=Least b s t i).
    { intros i l. pose proof (cutoff_bound _ _ _ _ h i l).
      pose proof (cutoff_bound _ _ _ _ k i l). unfold Least,minus,larger. lia. }
    unfold Bill,Space. apply Nat.le_antisymm;apply sum_le;intros i l;rewrite (w i l);lia. }
  change (Ever n c t <-> Ever n s t). split.
  - intro f. pose proof (proj2 (proj1 (exact_law n b c t) (at_budget _ _ _ _ f h))) as u.
    cbv beta in u. rewrite e in u.
    exists b. apply (proj2 (exact_law _ _ _ _)). split;[intros i hi;exact (Nat.lt_0_succ 0)|exact u].
  - intro f. pose proof (proj2 (proj1 (exact_law n b s t) (at_budget _ _ _ _ f k))) as u.
    cbv beta in u. rewrite <- e in u.
    exists b. apply (proj2 (exact_law _ _ _ _)). exact (conj pos u).
Qed.

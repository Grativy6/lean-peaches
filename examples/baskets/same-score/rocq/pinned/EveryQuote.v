From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems.

Definition Mark := nat -> bool.
Definition eachMark (p : Mark -> Prop) := forall v,p v.
Definition times (a b : nat) := a * b.
Fixpoint size (t:nat) (v:Mark) : nat :=
  match t with
  | O => 0
  | S u => size u v + (if v u then 1 else 0)
  end.

Fixpoint Ways (t k:nat) {struct t} : nat :=
  match t,k with
  | O,_ => 1
  | S _,O => 1
  | S u,S b => if u <=? b then 1 else Ways u (S b) + Ways u b
  end.

Fixpoint card (t k i x:nat) {struct t} : bool :=
  match t,k with
  | O,_ | S _,O => false
  | S u,S b =>
    if u <=? b then true else
    if i <? Ways u (S b) then
      if x =? u then false else card u (S b) i x
    else if x =? u then true else card u b (i-Ways u (S b)) x
  end.

Definition Sub : nat -> Mark -> Mark -> Prop :=
fun t a b => allN (fun x => implies (ltN x t)
  (implies (eqB (a x) lit) (eqB (b x) lit)))
.

Definition Support : Menu -> nat -> Mark :=
fun d i x => notB (d i x)
.

Definition HitList : nat -> nat -> Menu -> Mark -> Prop :=
fun t m d a => someN (fun i => both (ltN i m) (Sub t a (Support d i)))
.

Definition Sole : nat -> nat -> Menu -> nat -> Mark -> Prop :=
fun t m d i a => both (Sub t a (Support d i))
  (allN (fun j => implies (ltN j m) (implies (Sub t a (Support d j)) (eqN i j))))
.

Definition Irreducible : nat -> nat -> nat -> Menu -> Prop :=
fun t k m d => allN (fun i => implies (ltN i m)
  (someRead (fun a => both (leN (size t a) k) (Sole t m d i a))))
.

Definition Same : nat -> nat -> nat -> Menu -> nat -> Menu -> Prop :=
fun t k m d n e => eachMark (fun a => implies (leN (size t a) k)
  (iffP (HitList t m d a) (HitList t n e a)))
.

Definition Trim : nat -> nat -> Menu -> nat -> nat -> Mark :=
fun t k e j b x => andB (card t k b x) (Support e j x)
.

Definition Ticket : nat -> nat -> nat -> Menu -> nat -> Menu -> nat -> nat -> Prop :=
fun t k m d n e i z => someN (fun j => someN (fun b =>
  both (ltN j n) (both (ltN b (Ways t k))
    (both (eqN z (addN (times j (Ways t k)) b)) (Sole t m d i (Trim t k e j b))))))
.

Definition Specialists : nat -> nat -> Menu :=
fun t k i x => notB (card t k i x)
.

Definition Generalist : Menu :=
fun _ _ => off
.

Definition Factor : nat -> nat -> nat -> Prop :=
fun t k b => allN (fun m => allMenu (fun d => allN (fun n => allMenu (fun e =>
  implies (Irreducible t k m d) (implies (Same t k m d n e) (leN m (times n b)))))))
.

Definition Others : nat -> nat -> Menu -> nat -> Mark -> Prop :=
fun t m d i a => someN (fun j => both (ltN j m)
  (both (neN j i) (Sub t a (Support d j))))
.

Definition EdgeLaw : Prop :=
both (allN (fun t => eqN (Ways t zero) one))
  (allN (fun t => allN (fun k => implies (leN t k) (eqN (Ways t k) one))))
.

Definition PascalLaw : Prop :=
allN (fun t => allN (fun k => implies (ltN k t)
  (eqN (Ways (successor t) (successor k)) (addN (Ways t (successor k)) (Ways t k)))))
.

Definition SizeLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => implies (ltN b (Ways t k))
  (eqN (size t (card t k b)) (least t k)))))
.

Definition SpreadLaw : Prop :=
allN (fun t => allN (fun k => eachMark (fun a => implies (leN (size t a) k)
  (someN (fun b => both (ltN b (Ways t k)) (Sub t a (card t k b)))))))
.

Definition DistinctLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun c =>
  implies (ltN b (Ways t k)) (implies (ltN c (Ways t k))
    (implies (Sub t (card t k b) (card t k c)) (eqN b c)))))))
.

Definition AssignLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allN (fun n => allMenu (fun e =>
  implies (Irreducible t k m d) (implies (Same t k m d n e)
    (allN (fun i => implies (ltN i m) (someN (fun z =>
      both (ltN z (times n (Ways t k))) (Ticket t k m d n e i z))))))))))))
.

Definition UniqueLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allN (fun n => allMenu (fun e =>
  allN (fun i => allN (fun j => allN (fun z =>
    implies (ltN j m) (implies (Ticket t k m d n e i z)
      (implies (Ticket t k m d n e j z) (eqN i j))))))))))))
.

Definition BoundLaw : Prop :=
allN (fun t => allN (fun k => Factor t k (Ways t k)))
.

Definition SharpLaw : Prop :=
allN (fun t => allN (fun k =>
  both (Irreducible t k (Ways t k) (Specialists t k))
    (Same t k (Ways t k) (Specialists t k) one Generalist)))
.

Definition ExactLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b =>
  iffP (Factor t k b) (leN (Ways t k) b))))
.

Definition FullLaw : Prop :=
allN (fun t => allN (fun k =>
  implies (either (eqN k zero) (leN t k)) (Factor t k one)))
.

Definition PairsLaw : Prop :=
allN (fun t =>
  eqN (times two (Ways (successor (successor t)) two)) (times (successor t) (successor (successor t))))
.

Definition NextLaw : Prop :=
allN (fun t => allN (fun k => implies (ltN k t)
  (deny (Same t (successor k) (Ways t k) (Specialists t k) one Generalist))))
.

Definition DeleteLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d =>
  iffP (Irreducible t k m d) (allN (fun i => implies (ltN i m)
    (someRead (fun a => both (leN (size t a) k)
      (both (HitList t m d a) (deny (Others t m d i a)))))))))))
.

Definition WhenLaw : Prop :=
allN (fun t => allN (fun k =>
  iffP (Factor t k one) (either (eqN k zero) (leN t k))))
.

Definition ExampleLaw : Prop :=
both (eqN (Ways seventeen two) (times seventeen (power three)))
  (both (Irreducible seventeen two (Ways seventeen two) (Specialists seventeen two))
    (Same seventeen two (Ways seventeen two) (Specialists seventeen two) one Generalist))
.

Lemma monotone t a b (s:Sub t a b) : size t a <= size t b.
Proof.
  unfold Sub,allN,implies,ltN,eqB,lit in s.
  induction t as [|t IH];[reflexivity|].
  specialize (IH (fun x h => s x (Nat.lt_lt_succ_r _ _ h))).
  specialize (s t (Nat.lt_succ_diag_r t)).
  cbn [size]. destruct (a t),(b t);lia.
Qed.

Lemma same_bits t a b (s:Sub t a b) (n:size t b <= size t a) :
  forall x,x<t -> a x=b x.
Proof.
  unfold Sub,allN,implies,ltN,eqB,lit in s.
  induction t as [|t IH];[intros;lia|].
  assert (rest:Sub t a b) by (intros x l;exact (s x (Nat.lt_lt_succ_r _ _ l))).
  pose proof (monotone t a b rest).
  specialize (s t (Nat.lt_succ_diag_r t)).
  cbn [size] in n.
  assert (e:a t=b t).
  { destruct (a t),(b t);try reflexivity;lia. }
  rewrite e in n. intros x l. destruct (Nat.eq_dec x t) as [->|u];[exact e|].
  apply IH;try exact rest;lia.
Qed.

Lemma equal_size t a b (h:forall x,x<t -> a x=b x) : size t a=size t b.
Proof.
  apply Nat.le_antisymm;apply monotone;intros x l;rewrite (h x l);exact (fun u => u).
Qed.

Lemma max_size t : size t (fun _ => true)=t.
Proof. induction t;cbn [size];lia. Qed.

Lemma nil_size t : size t (fun _ => false)=0.
Proof. induction t;cbn [size];lia. Qed.

Lemma positive t k : 0<Ways t k.
Proof.
  revert k. induction t as [|t IH];intros [|k];cbn [Ways];try lia.
  specialize (IH k). destruct (t<=?k);lia.
Qed.

Theorem edge_law : EdgeLaw.
Proof.
  split.
  - intros [|t];reflexivity.
  - intros [|t] [|k] l;try reflexivity;unfold leN in l;try lia.
    unfold eqN,one. cbn [Ways]. rewrite (proj2 (Nat.leb_le t k) ltac:(lia)). reflexivity.
Qed.

Theorem pascal_law : PascalLaw.
Proof.
  intros t k l. unfold ltN in l. unfold eqN,successor,addN. cbn [Ways].
  rewrite (proj2 (Nat.leb_gt t k) l). reflexivity.
Qed.

Lemma left_card t k i x (l:k<t) (u:i<Ways t (S k)) :
  card (S t) (S k) i x=if x=?t then false else card t (S k) i x.
Proof.
  cbn [card]. rewrite (proj2 (Nat.leb_gt _ _) l),(proj2 (Nat.ltb_lt _ _) u). reflexivity.
Qed.

Lemma right_card t k i x (l:k<t) (u:Ways t (S k)<=i) :
  card (S t) (S k) i x=if x=?t then true else card t k (i-Ways t (S k)) x.
Proof.
  cbn [card]. rewrite (proj2 (Nat.leb_gt _ _) l),(proj2 (Nat.ltb_ge _ _) u). reflexivity.
Qed.

Theorem size_law : SizeLaw.
Proof.
  unfold SizeLaw,allN,implies,ltN,eqN,least.
  intro t. induction t as [|t IH];intros k i hi;[reflexivity|].
  destruct k as [|k].
  - rewrite Nat.min_0_r. transitivity (size (S t) (fun _ => false));[|apply nil_size]. apply equal_size. intros. reflexivity.
  - destruct (Nat.le_gt_cases t k) as [top|l].
    + rewrite Nat.min_l by lia. transitivity (size (S t) (fun _ => true));[|apply max_size].
      apply equal_size. intros x hx. cbn [card]. rewrite (proj2 (Nat.leb_le _ _) top). reflexivity.
    + cbn [Ways] in hi. rewrite (proj2 (Nat.leb_gt _ _) l) in hi.
      cbn [size]. destruct (Nat.lt_ge_cases i (Ways t (S k))) as [a|a].
      * rewrite (left_card _ _ i t l a),Nat.eqb_refl.
        rewrite (equal_size t _ (card t (S k) i)).
        -- rewrite (IH _ i a). lia.
        -- intros x hx. rewrite (left_card _ _ i x l a),(proj2 (Nat.eqb_neq x t) ltac:(lia)). reflexivity.
      * rewrite (right_card _ _ i t l a),Nat.eqb_refl.
        rewrite (equal_size t _ (card t k (i-Ways t (S k)))).
        -- rewrite IH by lia. lia.
        -- intros x hx. rewrite (right_card _ _ i x l a),(proj2 (Nat.eqb_neq x t) ltac:(lia)). reflexivity.
Qed.

Theorem spread_law : SpreadLaw.
Proof.
  unfold SpreadLaw,allN,eachMark,implies,leN,someN,both,ltN.
  intro t. induction t as [|t IH];intros k a h.
  - exists 0. split;[apply positive|]. intros x hx. unfold ltN in hx. lia.
  - destruct k as [|k].
    + exists 0. split;[apply positive|].
      assert (s:Sub (S t) (fun _ => false) a) by (intros x l u;discriminate).
      assert (u:size (S t) a<=size (S t) (fun _ => false)) by (rewrite nil_size;exact h).
      intros x hx v. rewrite <- (same_bits _ _ _ s u x hx) in v. discriminate.
    + destruct (Nat.le_gt_cases t k) as [top|l].
      * exists 0. split;[apply positive|]. intros x hx v.
        unfold eqB,lit. cbn [card]. rewrite (proj2 (Nat.leb_le _ _) top). reflexivity.
      * cbn [size] in h. cbn [Ways]. rewrite (proj2 (Nat.leb_gt _ _) l).
        destruct (a t) eqn:e.
        -- destruct (IH k a ltac:(lia)) as [i [b s]].
           exists (Ways t (S k)+i). split;[lia|]. intros x hx v. unfold ltN in hx.
           rewrite (right_card t k (Ways t (S k)+i) x l ltac:(lia)).
           replace (Ways t (S k)+i-Ways t (S k)) with i by lia.
           destruct (Nat.eqb_spec x t);[reflexivity|].
           apply s;[unfold ltN;lia|exact v].
        -- destruct (IH (S k) a ltac:(lia)) as [i [b s]].
           exists i. split;[lia|]. intros x hx v. unfold ltN in hx.
           rewrite (left_card _ _ i x l b).
           destruct (Nat.eqb_spec x t) as [->|ne].
           ++ rewrite e in v. discriminate.
           ++ apply s;[unfold ltN;lia|exact v].
Qed.

Lemma inject_card t k i j (hi:i<Ways t k) (hj:j<Ways t k)
    (same:forall x,x<t -> card t k i x=card t k j x) : i=j.
Proof.
  revert i j k hi hj same. induction t as [|t IH];intros i j k hi hj same.
  - cbn [Ways] in hi,hj. lia.
  - destruct k as [|k];cbn [Ways] in hi,hj;[lia|].
    destruct (Nat.leb_spec0 t k) as [top|l];[lia|].
    assert (less:k<t) by lia.
    pose proof (same t ltac:(lia)) as boundary.
    destruct (Nat.lt_ge_cases i (Ways t (S k))) as [a|a];
      destruct (Nat.lt_ge_cases j (Ways t (S k))) as [b|b].
    + apply (IH i j (S k) a b). intros x hx. specialize (same x ltac:(lia)).
      rewrite (left_card _ _ _ _ less a),(left_card _ _ _ _ less b),
        (proj2 (Nat.eqb_neq x t) ltac:(lia)) in same. exact same.
    + rewrite (left_card _ _ _ _ less a),(right_card _ _ _ _ less b),Nat.eqb_refl in boundary.
      discriminate.
    + rewrite (right_card _ _ _ _ less a),(left_card _ _ _ _ less b),Nat.eqb_refl in boundary.
      discriminate.
    + enough (i-Ways t (S k)=j-Ways t (S k)) by lia.
      apply (IH _ _ k);try lia. intros x hx. specialize (same x ltac:(lia)).
      rewrite (right_card _ _ _ _ less a),(right_card _ _ _ _ less b),
        (proj2 (Nat.eqb_neq x t) ltac:(lia)) in same. exact same.
Qed.

Theorem distinct_law : DistinctLaw.
Proof.
  intros t k i j hi hj s. apply (inject_card _ _ i j hi hj).
  apply same_bits;[exact s|].
  pose proof (size_law t k i hi) as a. pose proof (size_law t k j hj) as b.
  unfold eqN in a,b. rewrite a,b. reflexivity.
Qed.

Lemma follow t a b c (u:Sub t a b) (v:Sub t b c) : Sub t a c.
Proof. intros x l h. exact (v x l (u x l h)). Qed.

Lemma bound_slot b w j n (l:b<w) (h:j<n) : j*w+b<n*w.
Proof. nia. Qed.

Theorem assign_law : AssignLaw.
Proof.
  intros t k m d n e irr same i hi.
  destruct (irr i hi) as [a [small [good alone]]].
  destruct (proj1 (same a small) (ex_intro _ i (conj hi good))) as [j [hj other]].
  destruct (spread_law t k a small) as [b [hb sub]].
  assert (into:Sub t a (Trim t k e j b)).
  { intros x hx u. unfold eqB,lit,Trim,andB. apply Bool.andb_true_iff.
    exact (conj (sub x hx u) (other x hx u)). }
  assert (left:Sub t (Trim t k e j b) (card t k b)).
  { intros x hx u. exact (proj1 (proj1 (Bool.andb_true_iff _ _) u)). }
  assert (right:Sub t (Trim t k e j b) (Support e j)).
  { intros x hx u. exact (proj2 (proj1 (Bool.andb_true_iff _ _) u)). }
  assert (fits:size t (Trim t k e j b)<=k).
  { pose proof (monotone _ _ _ left). pose proof (size_law t k b hb) as s.
    unfold eqN,least in s. lia. }
  destruct (proj2 (same _ fits) (ex_intro _ j (conj hj right))) as [p [hp accepts]].
  assert (equal:i=p) by exact (alone p hp (follow _ _ _ _ into accepts)). subst p.
  exists (j*Ways t k+b). split;[exact (bound_slot _ _ _ _ hb hj)|].
  exists j,b. split;[exact hj|]. split;[exact hb|]. split;[reflexivity|].
  split;[exact accepts|]. intros l hl pass. exact (alone l hl (follow _ _ _ _ into pass)).
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros t k m d n e i j z hj [a [b [_ [hb [e1 [_ sole]]]]]] [x [y [_ [hy [e2 [ok _]]]]]].
  unfold eqN,addN,times in e1,e2. unfold ltN in hb,hy.
  assert (ax:a=x).
  { destruct (Nat.lt_trichotomy a x) as [lt|[eq|gt]];try assumption.
    - pose proof (bound_slot _ _ _ _ hb lt). lia.
    - pose proof (bound_slot _ _ _ _ hy gt). lia. }
  subst x. assert (ey:b=y) by lia. subst y. exact (sole j hj ok).
Qed.

Lemma finite_pick (p:nat -> nat -> Prop) m
    (h:forall i,i<m -> exists z,p i z) : exists f:View,forall i,i<m -> p i (f i).
Proof.
  induction m as [|m IH].
  - exists (fun _ => 0). intros;lia.
  - destruct (IH (fun i l => h i (Nat.lt_lt_succ_r _ _ l))) as [f ok].
    destruct (h m (Nat.lt_succ_diag_r m)) as [z last].
    exists (fun i => if i=?m then z else f i). intros i l.
    destruct (Nat.eqb_spec i m) as [->|ne];[exact last|]. apply ok. lia.
Qed.

Theorem bound_law : BoundLaw.
Proof.
  intros t k m d n e irr same.
  destruct (finite_pick (fun i z => z<n*Ways t k /\ Ticket t k m d n e i z) m
    (assign_law t k m d n e irr same)) as [f ok].
  apply (proj1 (capacity_law m (n*Ways t k))). exists f. split.
  - intros i hi. exact (proj1 (ok i hi)).
  - apply (proj2 (label_law m f)). intros i j hi hj eq. unfold eqN in eq.
    apply (unique_law t k m d n e i j (f i) hj);[exact (proj2 (ok i hi))|].
    rewrite eq. exact (proj2 (ok j hj)).
Qed.

Lemma supports t k i x : Support (Specialists t k) i x=card t k i x.
Proof. unfold Support,Specialists,notB. apply Bool.negb_involutive. Qed.

Lemma broad t a : HitList t 1 Generalist a.
Proof. exists 0. split;[apply Nat.lt_0_succ|]. intros x hx u. reflexivity. Qed.

Theorem sharp_law : SharpLaw.
Proof.
  intros t k. split.
  - intros i hi. exists (card t k i). split.
    + pose proof (size_law t k i hi) as l. unfold eqN,least in l. unfold leN. lia.
    + split.
      * intros x hx u. rewrite supports. exact u.
      * intros j hj u. apply (distinct_law _ _ _ _ hi hj). intros x hx l.
        rewrite <- (supports t k j x). exact (u x hx l).
  - intros a l. split;[intros;apply broad|]. intro _yes.
    destruct (spread_law t k a l) as [b [hb s]].
    exists b. split;[exact hb|]. intros x hx u. rewrite supports. exact (s x hx u).
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros t k b. split.
  - intro f. destruct (sharp_law t k) as [irr same].
    pose proof (f _ _ _ _ irr same) as p. unfold leN,times,one in *. lia.
  - intros price m d n e irr same.
    pose proof (bound_law _ _ _ _ _ _ irr same) as p. unfold leN,times in *. nia.
Qed.

Theorem full_law : FullLaw.
Proof.
  intros t k h. apply (proj2 (exact_law t k one)).
  destruct h as [e|l].
  - unfold eqN in e. subst k. pose proof (proj1 edge_law t) as s.
    unfold eqN in s. unfold leN. rewrite s. reflexivity.
  - pose proof (proj2 edge_law _ _ l) as s.
    unfold eqN in s. unfold leN. rewrite s. reflexivity.
Qed.

Lemma singleton t : Ways (S t) 1=S t.
Proof.
  induction t as [|t IH];[reflexivity|].
  pose proof (pascal_law (S t) 0 (Nat.lt_0_succ t)) as u.
  unfold eqN,successor,addN in u. rewrite u,IH. cbn [Ways]. lia.
Qed.

Theorem pairs_law : PairsLaw.
Proof.
  intro t. unfold eqN,times,two,successor.
  induction t as [|t IH];[reflexivity|].
  pose proof (pascal_law (S (S t)) 1 ltac:(unfold ltN;lia)) as u.
  unfold eqN,successor,addN in u. rewrite u,singleton. nia.
Qed.

Theorem next_law : NextLaw.
Proof.
  intros t k l eq. unfold ltN in l.
  pose proof (size_law t (S k) 0 (positive _ _)) as big.
  unfold eqN,least in big.
  destruct (proj2 (eq (card t (S k) 0) ltac:(unfold leN,successor;lia)) (broad _ _))
    as [i [hi s]].
  assert (sub:Sub t (card t (S k) 0) (card t k i)).
  { intros x hx a. rewrite <- (supports t k i x). exact (s x hx a). }
  pose proof (monotone _ _ _ sub).
  pose proof (size_law t k i hi) as u. unfold eqN,least in u. lia.
Qed.
Theorem delete_law : DeleteLaw.
Proof.
  intros t k m d. split.
  - intros irr i hi. destruct (irr i hi) as [a [l [good only]]].
    exists a. split;[exact l|]. split;[exists i;exact (conj hi good)|].
    intros [j [hj [ne other]]]. apply ne. symmetry. exact (only j hj other).
  - intros lost i hi. destruct (lost i hi) as [a [l [[j [hj pass]] no]]].
    assert (eq:j=i).
    { destruct (Nat.eq_dec j i) as [e|e];[assumption|]. exfalso. apply no.
      exists j. exact (conj hj (conj e pass)). }
    subst j. exists a. split;[exact l|]. split;[exact pass|].
    intros p hp yes. destruct (Nat.eq_dec p i) as [e|e];[symmetry;assumption|].
    exfalso. apply no. exists p. exact (conj hp (conj e yes)).
Qed.

Theorem when_law : WhenLaw.
Proof.
  intros t k. split;[|apply full_law]. intro h.
  pose proof (proj1 (exact_law t k one) h) as lim.
  unfold leN,one in lim. unfold either,leN,eqN,zero.
  destruct k as [|k];[left;reflexivity|]. right.
  destruct t as [|t];[lia|].
  cbn [Ways] in lim. destruct (Nat.leb_spec0 t k);[lia|].
  pose proof (positive t k). pose proof (positive t (S k)). lia.
Qed.

Theorem example_law : ExampleLaw.
Proof. split;[reflexivity|exact (sharp_law seventeen two)]. Qed.

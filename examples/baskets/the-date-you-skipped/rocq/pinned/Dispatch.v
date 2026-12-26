From Stdlib Require Import Arith Bool Lia.
Require Import RunNames Retired CompleteTable Keep Roof Fingerprint Partner.

Definition Scope := nat -> Seen -> Prop.
Definition allScope (p : Scope -> Prop) := forall d,p d.
Definition allOn : Seen := fun _ => true.
Definition patch (s : Seen) (k : nat) (b : bool) : Seen :=
  fun i => if Nat.eq_dec i k then b else s i.
Fixpoint follows (n : nat) (w s : Seen) (b : bool) : bool :=
  match n with
  | 0 => true
  | S k => andb (follows k w s b) (if w k then Bool.eqb (s k) b else true)
  end.
Fixpoint ways (n : nat) (f : Seen -> bool) : nat :=
  match n with
  | 0 => mark (f empty)
  | S k => ways k (fun s => f (patch s k true)) + ways k (fun s => f (patch s k false))
  end.

Definition Watched : nat -> Seen -> nat -> Prop :=
fun t w k => both (ltN k t) (eqB (w k) lit)
.

Definition Constant : nat -> Seen -> Seen -> bool -> Prop :=
fun t w s b => allN (fun k => implies (Watched t w k) (eqB (s k) b))
.

Definition Compatible : nat -> nat -> Seen -> nat -> Seen -> nat -> Seen -> Prop :=
fun n t w i s j r => allN (fun k => implies (Watched t w k)
  (LooksSame (Around n (s k)) i (Around n (r k)) j))
.

Definition Alternative : nat -> nat -> Seen -> Scope -> nat -> Seen -> Prop :=
fun n t w d i s => someN (fun j => both (ltN j n) (both (neN i j)
  (someSeen (fun r => both (d j r) (Compatible n t w i s j r)))))
.

Definition Free : Scope :=
fun _ _ => eqN zero zero
.

Definition Held : Scope :=
fun _ s => allN (fun k => eqB (s k) (s zero))
.

Definition Opposite : nat -> nat -> Seen -> Scope -> nat -> bool -> Prop :=
fun n t w d i b => someSeen (fun r => both (d (Turn n b i) r)
  (Constant t w r (notB b)))
.

Definition Survives : nat -> Seen -> Seen -> bool :=
fun t w s => orB (follows t w s lit) (follows t w s off)
.

Definition Remaining : nat -> Seen -> nat :=
fun t w => ways t (Survives t w)
.

Definition Outside : nat -> Seen -> nat :=
fun t w => count t (fun k => notB (w k))
.

Definition Reversible : nat -> Scope -> Prop :=
fun n d => allN (fun i => allN (fun j => allSeen (fun s =>
  implies (ltN i n) (implies (ltN j n) (implies (d i s)
    (d j (fun l => notB (s l))))))))
.

Definition Phases : Seen -> Scope :=
fun q _ s => either (allN (fun k => eqB (s k) (q k)))
  (allN (fun k => eqB (s k) (notB (q k))))
.

Definition EdgeLaw : Prop :=
allN (fun n => allN (fun i => allN (fun j => allB (fun b => allB (fun c =>
  implies (leN three n) (implies (ltN i n) (implies (ltN j n) (implies (neN i j)
    (iffP (LooksSame (Around n b) i (Around n c) j)
      (both (eqN j (Turn n b i)) (eqB c (notB b))))))))))))
.

Definition TraceLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allN (fun k =>
  allN (fun i => allSeen (fun s => allN (fun j => allSeen (fun r =>
    implies (leN three n) (implies (Watched t w k)
      (implies (ltN i n) (implies (ltN j n) (implies (neN i j)
        (iffP (Compatible n t w i s j r)
          (both (eqN j (Turn n (s k) i))
            (both (Constant t w s (s k)) (Constant t w r (notB (s k))))))))))))))))))
.

Definition ScopeLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allN (fun k =>
  allScope (fun d => allN (fun i => allSeen (fun s =>
    implies (leN three n) (implies (Watched t w k) (implies (ltN i n)
      (iffP (Alternative n t w d i s)
        (both (Constant t w s (s k)) (Opposite n t w d i (s k)))))))))))))
.

Definition BlankLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allScope (fun d =>
  allN (fun i => allSeen (fun s =>
    implies (allN (fun k => deny (Watched t w k)))
      (iffP (Alternative n t w d i s)
        (someN (fun j => both (ltN j n) (both (neN i j) (someSeen (d j))))))))))))
.

Definition HeldLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allN (fun i => allSeen (fun s =>
  implies (leN three n) (implies (ltN i n)
    (implies (Held i s) (Alternative n t w Held i s))))))))
.

Definition VoteLaw : Prop :=
allN (fun t => allSeen (fun w => allSeen (fun s => allB (fun b =>
  iffP (eqB (follows t w s b) lit) (Constant t w s b)))))
.

Definition ReaderLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allN (fun i => allSeen (fun s =>
  implies (leN three n) (implies (ltN i n)
    (iffP (Alternative n t w Free i s) (eqB (Survives t w s) lit))))))))
.

Definition BreakLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allN (fun i => allSeen (fun s =>
  allN (fun k => allN (fun l => allScope (fun d =>
    implies (leN three n) (implies (ltN i n) (implies (Watched t w k)
      (implies (Watched t w l) (implies (deny (eqB (s k) (s l)))
        (deny (Alternative n t w d i s))))))))))))))
.

Definition AllLaw : Prop :=
allN (fun t => eqN (ways t (fun _ => lit)) (power t))
.

Definition SideLaw : Prop :=
allN (fun t => allSeen (fun w => allB (fun b =>
  eqN (ways t (fun s => follows t w s b)) (power (Outside t w)))))
.

Definition SplitLaw : Prop :=
allN (fun t => allSeen (fun w => eqN (addN (Outside t w) (count t w)) t))
.

Definition CountLaw : Prop :=
allN (fun t => allSeen (fun w =>
  eqN (Remaining t w)
    (choose (sameN (count t w) zero) (power t) (double (power (Outside t w))))))
.

Definition FullLaw : Prop :=
allN (fun t => eqN (Remaining (successor t) allOn) two)
.

Definition OneLaw : Prop :=
allN (fun t => allSeen (fun w => implies (eqN (count t w) one)
  (eqN (Remaining t w) (power t))))
.

Definition MirrorLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allN (fun i => allSeen (fun s => allScope (fun d =>
  implies (leN three n) (implies (ltN i n) (implies (d i s) (implies (Reversible n d)
    (iffP (Alternative n t w d i s) (eqB (Survives t w s) lit)))))))))))
.

Definition PhaseLaw : Prop :=
allN (fun n => allSeen (fun q => Reversible n (Phases q)))
.

Theorem edge_law : EdgeLaw.
Proof.
  intros n i j b c hn hi hj ne. split.
  - intro e. pose proof (proj2 (around_iff n b i _) (conj hi eq_refl)) as z.
    destruct (collision_law _ _ _ _ ne e _ z) as [a _].
    split;[symmetry;assumption|].
    assert (q : b<>c).
    { intro r. subst c. exact (ne (visible_law n b i j hn hi hj e)). }
    destruct b,c;try reflexivity;congruence.
  - intros [a r]. unfold eqN in a. unfold eqB in r. subst j. subst c.
    exact (proj2 (proj2 (hidden_law n b i hn hi))).
Qed.

Lemma turn_unique n i b c (hn : 3<=n) (hi : i<n)
    (eq : Turn n b i=Turn n c i) : b=c.
Proof.
  destruct b,c;try reflexivity;
  unfold Turn,choose,testLT,sameN,subN,successor,one,zero in eq;
  cbn [negb] in eq; destruct (Nat.ltb_spec0 (S i) n), (Nat.eqb_spec i 0);lia.
Qed.

Theorem trace_law : TraceLaw.
Proof.
  intros n t w k i s j r hn hk hi hj ne. split.
  - intro e.
    pose proof (fun l h => proj1 (edge_law n i j (s l) (r l) hn hi hj ne) (e l h)) as f.
    pose proof (proj1 (f k hk)) as a.
    assert (u : Constant t w s (s k)).
    { intros l h. apply (turn_unique n i _ _ hn hi).
      exact (eq_trans (eq_sym (proj1 (f l h))) a). }
    split;[assumption|]. split;[assumption|].
    intros l h. exact (eq_trans (proj2 (f l h)) (f_equal notB (u l h))).
  - intros [a [u v]] l h.
    apply (proj2 (edge_law _ _ _ _ _ hn hi hj ne)).
    rewrite (u l h). exact (conj a (v l h)).
Qed.

Theorem scope_law : ScopeLaw.
Proof.
  intros n t w k d i s hn hk hi. split.
  - intros [j [hj [ne [r [q e]]]]].
    destruct (proj1 (trace_law _ _ _ _ _ _ _ _ hn hk hi hj ne) e) as [a [u v]].
    unfold eqN in a. subst j.
    split;[assumption|]. exists r. exact (conj q v).
  - intros [u [r [q v]]].
    destruct (hidden_law n (s k) i hn hi) as [hj [ne _]].
    exists (Turn n (s k) i). split;[assumption|]. split;[assumption|].
    exists r. split;[assumption|].
    apply (proj2 (trace_law _ _ _ _ _ _ _ _ hn hk hi hj ne)).
    exact (conj eq_refl (conj u v)).
Qed.

Theorem blank_law : BlankLaw.
Proof.
  intros n t w d i s miss. split.
  - intros [j [hj [ne [r [q _]]]]]. exists j. split;[assumption|].
    split;[assumption|]. now exists r.
  - intros [j [hj [ne [r q]]]]. exists j. split;[assumption|].
    split;[assumption|]. exists r. split;[assumption|].
    intros k h. exact (False_rect _ (miss k h)).
Qed.

Theorem held_law : HeldLaw.
Proof.
  intros n t w i s hn hi a.
  destruct (hidden_law n (s zero) i hn hi) as [hj [ne z]].
  exists (Turn n (s zero) i). split;[assumption|]. split;[assumption|].
  exists (fun _ => notB (s zero)). split;[intro;reflexivity|].
  intros k h. rewrite (a k). exact z.
Qed.

Theorem vote_law : VoteLaw.
Proof.
  intros t w s b. induction t as [|k ih].
  - split;[intros _ l [a _];unfold ltN in a;lia|reflexivity].
  - unfold iffP. cbn [follows]. unfold eqB,lit at 1. rewrite Bool.andb_true_iff. split.
    + intros [e a] l [u v]. unfold ltN in u. unfold eqB,lit in v.
      destruct (Nat.eq_dec l k).
      * subst l. rewrite v in a. exact (proj1 (Bool.eqb_true_iff _ _) a).
      * apply (proj1 ih e). split;[unfold ltN;lia|exact v].
    + intro f. split.
      * apply (proj2 ih). intros l [u v]. unfold ltN in u.
        apply f. split;[unfold ltN;lia|assumption].
      * destruct (w k) eqn:v;[|reflexivity].
        apply Bool.eqb_true_iff. exact (f k (conj (Nat.lt_succ_diag_r _) v)).
Qed.

Lemma witnessed t w : count t w<>0 <-> exists k,Watched t w k.
Proof.
  induction t as [|t ih].
  - cbn [count]. split;[lia|intros [k [a _]];unfold ltN in a;lia].
  - cbn [count]. split.
    + intro h. destruct (w t) eqn:v.
      * exists t. exact (conj (Nat.lt_succ_diag_r _) v).
      * destruct (proj1 ih ltac:(lia)) as [k [p q]]. exists k.
        split;[unfold ltN in *;lia|assumption].
    + intros [k [u v]]. unfold ltN in u. destruct (Nat.eq_dec k t).
      * subst k. unfold eqB,lit in v. rewrite v. lia.
      * assert (e : count t w<>0).
        { apply ih. exists k. split;[unfold ltN;lia|assumption]. }
        lia.
Qed.

Lemma consistent t w s :
  Survives t w s=true <-> exists b,Constant t w s b.
Proof.
  unfold Survives,orB. rewrite Bool.orb_true_iff. split.
  - intros [d|d].
    + exists lit. exact (proj1 (vote_law _ _ _ _) d).
    + exists off. exact (proj1 (vote_law _ _ _ _) d).
  - intros [b d]. destruct b.
    + left. exact (proj2 (vote_law _ _ _ _) d).
    + right. exact (proj2 (vote_law _ _ _ _) d).
Qed.

Theorem mirror_law : MirrorLaw.
Proof.
  intros n t w i s d hn hi a rev. split.
  - intro x. apply (proj2 (consistent _ _ _)).
    destruct (Nat.eq_dec (count t w) 0) as [z|z].
    + exists lit. intros k h. exfalso.
      apply (proj2 (witnessed t w));[exists k;assumption|assumption].
    + destruct (proj1 (witnessed t w) z) as [k hk]. exists (s k).
      exact (proj1 (proj1 (scope_law _ _ _ _ _ _ _ hn hk hi) x)).
  - intro e. destruct (proj1 (consistent t w s) e) as [b q].
    destruct (hidden_law n b i hn hi) as [hj [ne v]].
    exists (Turn n b i). split;[assumption|]. split;[assumption|].
    exists (fun k => notB (s k)). split;[exact (rev _ _ _ hi hj a)|].
    intros k hk. rewrite (q k hk). exact v.
Qed.

Theorem reader_law : ReaderLaw.
Proof.
  intros n t w i s hn hi. apply (mirror_law _ _ _ _ _ Free hn hi eq_refl).
  intros. unfold Reversible,allN,allSeen,implies,Free,eqN. intros. reflexivity.
Qed.

Theorem break_law : BreakLaw.
Proof.
  intros n t w i s k l d hn hi hk hl diff other.
  exact (diff (eq_sym (proj1 (proj1 (scope_law _ _ _ _ _ _ _ hn hk hi) other) l hl))).
Qed.

Theorem phase_law : PhaseLaw.
Proof.
  intros n q i j s _ _ [e|e].
  - right. intro k. exact (f_equal notB (e k)).
  - left. intro k. unfold eqB. rewrite (e k). apply Bool.negb_involutive.
Qed.

Lemma scan_ext t f g (a : forall s,f s=g s) : ways t f=ways t g.
Proof.
  revert f g a. induction t as [|t ih];intros f g e;cbn [ways].
  - now rewrite e.
  - f_equal;apply ih;intro s;apply e.
Qed.

Lemma zero_vote t : ways t (fun _ => false)=0.
Proof. induction t;cbn [ways mark];lia. Qed.

Lemma power_step t : power (S t)=power t+power t.
Proof. unfold power. rewrite Nat.pow_succ_r by lia. lia. Qed.

Theorem all_law : AllLaw.
Proof.
  intro t. unfold eqN,lit. induction t as [|t ih];[reflexivity|].
  cbn [ways]. rewrite power_step. now rewrite ih.
Qed.

Lemma patch_top s b k : patch s k b k=b.
Proof. unfold patch. now destruct (Nat.eq_dec k k). Qed.

Lemma patch_early s k b t (h : t<k) : patch s k b t=s t.
Proof. unfold patch. destruct (Nat.eq_dec t k);[lia|reflexivity]. Qed.

Lemma patch_keeps t k w s b v (h : t<=k) :
  follows t w (patch s k v) b=follows t w s b.
Proof.
  induction t as [|t ih];[reflexivity|]. cbn [follows].
  rewrite ih,patch_early by lia. reflexivity.
Qed.

Lemma clip t w b v :
  ways t (fun s => follows (S t) w (patch s t v) b)=
  if (if w t then Bool.eqb v b else true)
    then ways t (fun s => follows t w s b) else 0.
Proof.
  destruct (if w t then Bool.eqb v b else true) eqn:h.
  - apply scan_ext. intro s. cbn [follows].
    rewrite patch_keeps,patch_top,h by lia. apply Bool.andb_true_r.
  - rewrite <- (zero_vote t). apply scan_ext. intro s. cbn [follows].
    rewrite patch_keeps,patch_top,h by lia. apply Bool.andb_false_r.
Qed.

Theorem side_law : SideLaw.
Proof.
  intros t w b. unfold eqN,Outside. induction t as [|t ih];[reflexivity|].
  change (ways t (fun s => follows (S t) w (patch s t true) b)+
          ways t (fun s => follows (S t) w (patch s t false) b) =
          power (count t (fun k => notB (w k)) + (if notB (w t) then 1 else 0))).
  rewrite !clip,ih. destruct (w t),b;cbn [notB negb Bool.eqb].
  all: first [now rewrite Nat.add_0_r,Nat.add_0_r | now rewrite Nat.add_0_r | idtac].
  all: try rewrite Nat.add_1_r,power_step;lia.
Qed.

Theorem split_law : SplitLaw.
Proof.
  intros t w. unfold Outside,eqN,addN. induction t as [|k ih];[reflexivity|].
  cbn [count]. destruct (w k);cbn [notB negb];lia.
Qed.

Lemma union_votes t f g :
  ways t (fun s => f s || g s)+ways t (fun s => f s && g s)=ways t f+ways t g.
Proof.
  revert f g. induction t as [|t ih];intros f g;cbn [ways].
  - destruct (f empty),(g empty);reflexivity.
  - pose proof (ih (fun s => f (patch s t true)) (fun s => g (patch s t true))).
    pose proof (ih (fun s => f (patch s t false)) (fun s => g (patch s t false))). lia.
Qed.

Theorem count_law : CountLaw.
Proof.
  intros t w. unfold Remaining,eqN,choose,zero,sameN.
  destruct (Nat.eqb_spec (count t w) 0) as [v|v].
  - transitivity (ways t (fun _ => lit));[|apply all_law].
    apply scan_ext. intro s. apply (proj2 (consistent _ _ _)).
    exists true. intros k hk.
    exfalso. apply (proj2 (witnessed t w));[exists k;exact hk|exact v].
  - destruct (proj1 (witnessed t w) v) as [k hk].
    assert (z : ways t (fun s => follows t w s lit && follows t w s off)=0).
    { rewrite <- (zero_vote t). apply scan_ext. intro s.
      destruct (follows t w s lit) eqn:a, (follows t w s off) eqn:b;try reflexivity.
      pose proof (proj1 (vote_law t w s lit) a k hk) as l.
      pose proof (proj1 (vote_law t w s off) b k hk) as r.
      unfold lit,off,eqB in l,r. congruence. }
    pose proof (union_votes t (fun s => follows t w s lit) (fun s => follows t w s off)) as e.
    cbv beta in e. rewrite z,Nat.add_0_r,(side_law t w lit),(side_law t w off) in e. exact e.
Qed.

Lemma watch_all t : count t allOn=t.
Proof. induction t; [reflexivity|]. cbn [count allOn]. lia. Qed.

Theorem full_law : FullLaw.
Proof.
  intro t. unfold successor,eqN. pose proof (split_law (S t) allOn) as z.
  unfold eqN,addN in z. rewrite watch_all in z.
  rewrite (count_law _ _),watch_all. replace (Outside (S t) allOn) with 0 by lia.
  reflexivity.
Qed.

Theorem one_law : OneLaw.
Proof.
  intros t w h. pose proof (split_law t w) as z. unfold eqN,addN in z.
  rewrite h in z. unfold one in z. unfold eqN.
  rewrite (count_law _ _),h. change (power (Outside t w)+power (Outside t w)=power t).
  rewrite <-power_step. f_equal. lia.
Qed.

From Stdlib Require Import ZArith Arith PeanoNat Lia Bool.
Require Import IntegerForms.
Open Scope nat_scope.

Definition Table:=nat->nat->bool.
Definition Meet n (a:Table) := exists k, forall i, i<=n -> a k i=true.
Definition Covers n h (a:Table) (P:nat->Form) (head:nat->Z) (debt:nat->nat) :=
  (forall k, shape n (head k) (P k)) /\
  (forall k i, i<=n -> a k i=true -> reads n (debt k) (P k) (h i)).
Definition Forces n h a :=
  forall P head debt, Covers n h a P head debt -> exists k, (two (debt k)|head k)%Z.

Theorem common n h a (inc:rising h) (same:Meet n a) : Forces n h a.
Proof.
  destruct same as [k all]. intros P head debt [sh paid].
  exists k. eapply leading;[exact (sh k)|exact inc|].
  intros i bound. exact (paid k i bound (all i bound)).
Qed.

Fixpoint omitted n (f:nat->bool) : option nat :=
  match n with
  | 0 => if f 0 then None else Some 0
  | S j => if f (S j) then omitted j f else Some (S j)
  end.

Lemma status n f :
  match omitted n f with
  | None => forall i, i<=n -> f i=true
  | Some j => j<=n /\ f j=false
  end.
Proof.
  induction n;cbn [omitted].
  - destruct (f 0) eqn:eq;[intros;replace i with 0 by lia;assumption|auto].
  - destruct (f (S n)) eqn:current;[|auto].
    destruct (omitted n f) as [j|].
    + split;[lia|tauto].
    + intros i hi. destruct (Nat.eq_dec i (S n));[subst;exact current|apply IHn;lia].
Qed.

Definition pack (h:nat->nat) n j i := if Nat.eq_dec i j then h n else h i.

Lemma roots n h j i (hj:j<=n) (hi:i<=n) (diff:i<>j) :
  product (pack h n j) n (two (h i)) 1%Z = 0%Z.
Proof.
  destruct (Nat.eq_dec i n) as [last|early].
  - subst i. pose proof (has_root (pack h n j) n j ltac:(lia)) as hit.
    assert (eq:pack h n j j=h n) by (unfold pack;destruct (Nat.eq_dec j j);congruence).
    rewrite eq in hit;exact hit.
  - pose proof (has_root (pack h n j) n i ltac:(lia)) as hit.
    assert (eq:pack h n j i=h i) by (unfold pack;destruct (Nat.eq_dec i j);congruence).
    rewrite eq in hit;exact hit.
Qed.

(* The coefficient of the constructed family tests whether the row is full.
   If one entry is missing, use n exact roots and coefficient 1/2. *)
Definition rootTable h n (a:Table) k :=
  match omitted n (a k) with
  | Some j => product (pack h n j) n
  | None => fun x y:Z=>0%Z
  end.
Definition lead n (a:Table) k :=
  match omitted n (a k) with Some _=>1%Z|None=>0%Z end.
Lemma zero_shape n : shape n 0 (fun _ _=>0%Z).
Proof.
  induction n.
  - constructor;reflexivity.
  - eapply extend with (c:=0%Z);[exact IHn|intros;ring].
Qed.

Lemma planned n h a : Covers n h a (rootTable h n a) (lead n a) (fun _=>1).
Proof.
  split.
  - intro k. unfold lead,rootTable.
    destruct (omitted n (a k)); [apply monic|apply zero_shape].
  - intros k i bound yes. exists 1%Z,1%Z.
    split;[exists 0%Z;reflexivity|]. split;[exists 0%Z;reflexivity|].
    rewrite Z.mul_1_r. unfold rootTable.
    pose proof (status n (a k)) as rule. destruct (omitted n (a k)) as [j|].
    + rewrite roots;[apply Z.divide_0_r|tauto|assumption|destruct rule as [_ missed];intro eq;subst;congruence].
    + apply Z.divide_0_r.
Qed.

Theorem necessary n h a (force:Forces n h a) : Meet n a.
Proof.
  destruct (force _ _ _ (planned n h a)) as [k actual].
  exists k. pose proof (status n (a k)) as rule. unfold lead in actual.
  destruct (omitted n (a k));[|exact rule].
  change (2|1)%Z in actual. destruct actual as [u eq]. lia.
Qed.

Definition omitOne n k i := negb (Nat.eqb i (k mod (S n))).
Theorem quorum n : ~ Meet n (omitOne n).
Proof.
  intros [k all]. specialize (all (k mod S n) ltac:(pose proof (Nat.mod_upper_bound k (S n) ltac:(lia));lia)).
  unfold omitOne in all. rewrite Nat.eqb_refl in all;discriminate.
Qed.
Theorem repeated n j (hj:j<=n) start :
   exists k, start<=k /\ forall i, i<=n -> i<>j -> omitOne n k i=true.
Proof.
  exists (j+start*S n). split;[nia|]. intros i _ ne.
  unfold omitOne. apply negb_true_iff, Nat.eqb_neq.
  rewrite Nat.Div0.mod_add, Nat.mod_small by lia;assumption.
Qed.

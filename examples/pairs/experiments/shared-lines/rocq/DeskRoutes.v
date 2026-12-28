From Stdlib Require Import Arith Lia Bool Classical_Prop.

Definition both (p q : Prop) := p /\ q.
Definition either (p q : Prop) := p \/ q.
Definition deny (p : Prop) := ~ p.
Definition implies (p q : Prop) := p -> q.
Definition iffP (p q : Prop) := p <-> q.
Definition allP (p : Prop -> Prop) := forall a, p a.
Definition allType (p : Type -> Prop) := forall T, p T.
Definition allOf (T : Type) (p : T -> Prop) := forall x, p x.
Definition someAnswer (p : bool -> Prop) := exists a, p a.
Definition isYes (a : bool) := a = true.
Definition graph (V : Type) := V -> V -> Prop.
Inductive ways (V : Type) (g : graph V) (s : V) : V -> Prop :=
  | here : ways V g s s
  | step : forall u v, ways V g s u -> g u v -> ways V g s v.
Definition wall V (g : graph V) s t :=
  exists left : V -> Prop, left s /\ ~left t /\ forall x y, left x -> g x y -> left y.
Definition clean V (g : graph V) := forall x y, g x y -> ~ ways V g y x.
Definition add V (g : graph V) p c : graph V := fun x y => g x y \/ (x=p /\ y=c).
Definition family V := graph V -> Prop.
Definition sub V (g k : graph V) := forall i j, g i j -> k i j.
Definition bounds V (f : family V) lo hi :=
  f lo /\ f hi /\ forall g, f g -> sub V lo g /\ sub V g hi.
Record Proposal (W V : Type) := {
  net : W -> graph V; parent : V; child : V;
  valid : forall w, clean V (net w);
  absent : forall w, ~net w parent child
}.
Arguments net {W V} _ _ _ _.
Arguments parent {W V} _.
Arguments child {W V} _.
Record Scope (W : Type) := {
  admits : W -> Prop; live : exists w, admits w
}.
Arguments admits {W} _ _.
Definition allQuestion W V (p : Proposal W V -> Prop) := forall q, p q.
Definition allScope W (p : Scope W -> Prop) := forall s, p s.
Definition inSome W (s : Scope W) (p : W -> Prop) := exists i, admits s i /\ p i.
Definition safe W V (q : Proposal W V) (i : W) :=
  clean V (add V (net q i) (parent q) (child q)).
Definition returns W V (q : Proposal W V) (i : W) :=
  ways V (net q i) (child q) (parent q).
Definition separates W V (q : Proposal W V) (i : W) :=
  wall V (net q i) (child q) (parent q).
Definition mixed W V (q : Proposal W V) (s : Scope W) :=
  inSome W s (safe W V q) /\ inSome W s (fun i => ~ safe W V q i).
Definition Port := (nat * bool)%type.
Definition allN (p : nat -> Prop) := forall n, p n.
Definition allSwitch (p : (nat -> bool) -> Prop) := forall f, p f.
Definition ltN (i j : nat) := i < j.
Definition neN (i j : nat) := i <> j.
Definition eqB (a b : bool) := a = b.
Definition dark (b : bool) := b = false.
Definition top (i : nat) : Port := (i,false).
Definition entry := top 0.
Definition toggle (w : nat -> bool) (j i : nat) := if Nat.eqb i j then negb (w i) else w i.
Fixpoint track (w : nat -> bool) (n : nat) :=
  match n with
  | 0 => false
  | S k => xorb (track w k) (w k)
  end.
Definition rail (n : nat) (w : nat -> bool) (u v : Port) :=
  fst u < n /\ fst v = S (fst u) /\ snd v = xorb (snd u) (w (fst u)).

Definition CutLaw : Prop :=
allType (fun V => allOf (graph V) (fun g =>
  allOf V (fun s => allOf V (fun t =>
    iffP (wall V g s t) (deny (ways V g s t))))))
.

Definition ChainLaw : Prop :=
allType (fun V => allOf (family V) (fun f =>
  allOf (graph V) (fun lo => allOf (graph V) (fun hi =>
    allOf V (fun s => allOf V (fun t =>
      implies (bounds V f lo hi)
        (iffP (someAnswer (fun a => allOf (graph V) (fun g =>
                implies (f g) (iffP (isYes a) (ways V g s t)))))
              (either (ways V lo s t) (wall V hi s t)))))))))
.

Definition InsertLaw : Prop :=
allType (fun V => allOf (graph V) (fun g =>
  allOf V (fun p => allOf V (fun c =>
    implies (clean V g)
      (iffP (clean V (add V g p c)) (deny (ways V g c p)))))))
.

Definition SelfLaw : Prop :=
allType (fun V => allOf (graph V) (fun g =>
  allOf V (fun i => deny (clean V (add V g i i)))))
.

Definition WeakLaw : Prop :=
allType (fun W => allType (fun V => allQuestion W V (fun q => allScope W (fun s =>
  iffP (mixed W V q s)
    (both (inSome W s (separates W V q))
          (inSome W s (fun i => deny (deny (returns W V q i)))))))))
.

Definition StableLaw : Prop :=
allType (fun W => allType (fun V => allQuestion W V (fun q => allScope W (fun s =>
  implies (allOf W (fun i => either (returns W V q i) (deny (returns W V q i))))
    (iffP (mixed W V q s)
      (both (inSome W s (separates W V q)) (inSome W s (returns W V q))))))))
.

Definition MixedLaw : Prop :=
allType (fun W => allType (fun V => allQuestion W V (fun q => allScope W (fun s =>
  iffP (mixed W V q s)
    (both (inSome W s (separates W V q)) (inSome W s (returns W V q)))))))
.

Definition DneLaw : Prop :=
iffP MixedLaw (allP (fun P => implies (deny (deny P)) P))
.

Definition ReturnRail : nat -> (nat -> bool) -> Prop :=
fun n w => ways Port (rail n w) entry (top n)
.

Definition RailLaw : Prop :=
allN (fun n => allSwitch (fun w =>
  both (clean Port (rail n w)) (iffP (ReturnRail n w) (dark (track w n)))))
.

Definition OtherLaw : Prop :=
allSwitch (fun w => allN (fun j => allN (fun i =>
  both (implies (neN i j) (eqB (toggle w j i) (w i)))
       (eqB (toggle (toggle w j) j i) (w i)))))
.

Definition FlipLaw : Prop :=
allN (fun n => allSwitch (fun w => allN (fun j =>
  implies (ltN j n)
    (iffP (ReturnRail n (toggle w j)) (deny (ReturnRail n w))))))
.

Definition LoopLaw : Prop :=
allN (fun n => allSwitch (fun w => allN (fun j =>
  implies (ltN j n)
    (iffP (clean Port (add Port (rail n (toggle w j)) (top n) entry))
          (deny (clean Port (add Port (rail n w) (top n) entry)))))))
.

Lemma extend V (g k : graph V) s t :
  sub V g k -> ways V g s t -> ways V k s t.
Proof.
  intros le path. induction path as [|u v prior ih edge].
  - apply here.
  - exact (step V k s u v ih (le u v edge)).
Qed.

Lemma compose V (g : graph V) a b c :
  ways V g a b -> ways V g b c -> ways V g a c.
Proof.
  intros pre post. induction post as [|x y prior ih edge].
  - exact pre.
  - exact (step V g a x y ih edge).
Qed.

Theorem cut_law : CutLaw.
Proof.
  intros V g s t. split.
  - intros [side [start [outside closed]]] path. apply outside.
    clear outside. induction path as [|x y prior ih edge].
    + exact start.
    + exact (closed x y ih edge).
  - intro no. exists (ways V g s). repeat split.
    + apply here.
    + exact no.
    + intros x y prior edge. exact (step V g s x y prior edge).
Qed.

Theorem chain_law : ChainLaw.
Proof.
  intros V f lo hi s t [least [greatest bounds']]. split.
  - intros [[|] ok].
    + left. apply (proj1 (ok lo least)). reflexivity.
    + right. apply (proj2 (cut_law _ _ _ _)). intro path.
      pose proof (proj2 (ok hi greatest) path) as absurd. discriminate absurd.
  - intros [route|fence].
    + exists true. intros g fit. split.
      * intros _. exact (extend _ _ _ _ _ (proj1 (bounds' g fit)) route).
      * intros _. reflexivity.
    + exists false. intros g fit. split.
      * intro impossible. discriminate impossible.
      * intro path. exfalso. apply (proj1 (cut_law _ _ _ _) fence).
        exact (extend _ _ _ _ _ (proj2 (bounds' g fit)) path).
Qed.

Lemma cross V (g : graph V) p c s t :
  ways V (add V g p c) s t ->
  ways V g s t \/ (ways V g s p /\ ways V g c t).
Proof.
  intro path. induction path as [|u v prior ih edge].
  - left. apply here.
  - destruct edge as [e | [-> ->]].
    + destruct ih as [a | [a b]].
      * left. exact (step _ _ _ _ _ a e).
      * right. split; [exact a|exact (step _ _ _ _ _ b e)].
    + right. split; [tauto|apply here].
Qed.

Theorem insert_law : InsertLaw.
Proof.
  intros V g p c good. split.
  - intros ok back. apply (ok p c (or_intror (conj eq_refl eq_refl))).
    eapply extend; [|exact back]. intros x y e. now left.
  - intros blocked x y edge rev.
    destruct edge as [old|[-> ->]].
    + destruct (cross _ _ _ _ _ _ rev) as [pre|[pre post]].
      * exact (good x y old pre).
      * apply blocked. exact (compose _ _ _ _ _ (step V g c x y post old) pre).
    + destruct (cross _ _ _ _ _ _ rev) as [pre|[pre post]]; exact (blocked pre).
Qed.

Theorem self_law : SelfLaw.
Proof.
  intros V g i safe'. apply (safe' i i (or_intror (conj eq_refl eq_refl))). apply here.
Qed.

Lemma fits W V (q : Proposal W V) i : safe W V q i <-> ~returns W V q i.
Proof. exact (insert_law V (net q i) (parent q) (child q) (valid W V q i)). Qed.

Lemma cut_fit W V (q : Proposal W V) i : safe W V q i <-> separates W V q i.
Proof.
  rewrite fits. symmetry. apply cut_law.
Qed.

Theorem weak_law : WeakLaw.
Proof.
  intros W V q s. split.
  - intros [[i [a h]] [j [b k]]]. split.
    + exists i. split; [exact a|exact (proj1 (cut_fit _ _ _ _) h)].
    + exists j. split; [exact b|]. intro no. exact (k (proj2 (fits _ _ _ _) no)).
  - intros [[i [a h]] [j [b k]]]. split.
    + exists i. split; [exact a|exact (proj2 (cut_fit _ _ _ _) h)].
    + exists j. split; [exact b|]. intro ok. exact (k (proj1 (fits _ _ _ _) ok)).
Qed.

Theorem stable_law : StableLaw.
Proof.
  intros W V q s decide'. split.
  - intro m. destruct (proj1 (weak_law W V q s) m) as [a [j [b k]]].
    split; [exact a|]. exists j. split; [exact b|].
    destruct (decide' j) as [path|no]; [exact path|exfalso; exact (k no)].
  - intros [a [j [b path]]]. apply (proj2 (weak_law W V q s)).
    split; [exact a|]. exists j. split; [exact b|]. intro no. exact (no path).
Qed.

Definition sample (P : Prop) (w i j : bool) := i=false /\ j=true /\ w=true /\ P.

Lemma no_back P w x y : ways bool (sample P w) x y -> y=x \/ sample P w x y.
Proof.
  intro path. induction path as [|u v prior ih edge].
  - now left.
  - destruct ih as [->|[_ [bad _]]].
    + now right.
    + destruct edge as [wrong _]. congruence.
Qed.

Definition trial (P : Prop) : Proposal bool bool.
Proof.
  refine {|net := sample P; parent := true; child := false|}.
  - intros w i j [-> [-> rest]] back.
    destruct (no_back _ _ _ _ back) as [bad|[bad _]]; discriminate bad.
  - intros w [bad _]. discriminate bad.
Defined.

Definition bothWorlds : Scope bool :=
  {| admits := fun _ => True; live := ex_intro _ false I |}.

Lemma trial_return (P : Prop) w :
   returns bool bool (trial P) w <-> w=true /\ P.
Proof.
  split.
  - intro path. destruct (no_back P w false true path) as [bad|[_ [_ h]]].
    + discriminate bad.
    + exact h.
  - intro h. exact (step bool (sample P w) false false true
      (here bool (sample P w) false) (conj eq_refl (conj eq_refl h))).
Qed.

Theorem dne_law : DneLaw.
Proof.
  split.
  - intros result P nn.
    assert (m : mixed bool bool (trial P) bothWorlds).
    { split.
      - exists false. split; [exact I|]. apply (proj2 (fits _ _ _ _)).
        intro path. destruct (proj1 (trial_return _ _) path) as [bad _]. discriminate bad.
      - exists true. split; [exact I|]. intro ok. apply nn.
        intro p. apply (proj1 (fits _ _ _ _) ok).
        exact (proj2 (trial_return _ _) (conj eq_refl p)). }
    destruct (proj1 (result bool bool (trial P) bothWorlds) m) as [_ [j [_ back]]].
    exact (proj2 (proj1 (trial_return _ _) back)).
  - intros nn W V q s. split.
    + intro m. destruct (proj1 (weak_law W V q s) m) as [a [j [b k]]].
      split; [exact a|]. exists j. split; [exact b|exact (nn _ k)].
    + intros [a [j [b path]]]. apply (proj2 (weak_law W V q s)).
      split; [exact a|]. exists j. split; [exact b|]. intro no. exact (no path).
Qed.

Theorem mixed_law : MixedLaw.
Proof.
  apply (proj2 dne_law). intros P h. destruct (classic P) as [p|np].
  - exact p.
  - exfalso. exact (h np).
Qed.

Lemma level n w u v : ways Port (rail n w) u v -> fst u <= fst v.
Proof.
  intro h. induction h as [|x y pre ih edge].
  - apply Nat.le_refl.
  - destruct edge as [_ [e _]]. lia.
Qed.

Lemma follows n w v : ways Port (rail n w) entry v -> snd v = track w (fst v).
Proof.
  intro h. induction h as [|x y pre ih edge].
  - reflexivity.
  - destruct edge as [_ [e f]]. now rewrite f,e,ih.
Qed.

Lemma ride n w k : k <= n -> ways Port (rail n w) entry (k,track w k).
Proof.
  intro bound. induction k as [|k ih].
  - apply here.
  - apply (step _ _ _ (k,track w k)); [apply ih; lia|].
    unfold rail. cbn. repeat split. lia.
Qed.

Theorem rail_law : RailLaw.
Proof.
  intros n w. split.
  - intros x y [_ [edge _]] back. apply level in back. lia.
  - split.
    + intro h. symmetry. exact (follows _ _ _ h).
    + intro h. pose proof (ride n w n (Nat.le_refl n)) as path.
      unfold dark in h. now rewrite h in path.
Qed.

Theorem other_law : OtherLaw.
Proof.
  intros w j i. unfold both, implies, eqB, neN, toggle.
  destruct (Nat.eqb_spec i j); [rewrite negb_involutive|]; intuition congruence.
Qed.

Lemma toggle_track w j n :
    track (toggle w j) n = if j <? n then negb (track w n) else track w n.
Proof.
  induction n as [|k ih].
  - destruct (Nat.ltb_spec0 j 0); [lia|reflexivity].
  - change (xorb (track (toggle w j) k) (toggle w j k) =
          if j <? S k then negb (xorb (track w k) (w k)) else xorb (track w k) (w k)).
    rewrite ih. unfold toggle.
    destruct (Nat.ltb_spec0 j k), (Nat.ltb_spec0 j (S k)), (Nat.eqb_spec k j);
      try lia; destruct (track w k), (w k); reflexivity.
Qed.

Theorem flip_law : FlipLaw.
Proof.
  intros n w j hj. unfold iffP, deny.
  rewrite (proj2 (rail_law _ _)), (proj2 (rail_law _ _)), toggle_track.
  unfold dark, ltN in *. destruct (Nat.ltb_spec0 j n); [|lia].
  destruct (track w n); cbn; intuition discriminate.
Qed.

Theorem loop_law : LoopLaw.
Proof.
  intros n w j hj.
  assert (fit : forall u, clean Port (add Port (rail n u) (top n) entry) <-> ~ ReturnRail n u).
  { intro u. exact (insert_law _ _ _ _ (proj1 (rail_law n u))). }
  unfold iffP, deny. rewrite !fit, (flip_law n w j hj). reflexivity.
Qed.

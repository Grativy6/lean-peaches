(* Three reviewers. Scope shape versus a particular batch of reports.
   Each scope says which fields a reviewer sees. A row fills in every field,
   but its values outside the reviewer's scope are ignored. No field equality
   test, extensionality principle, or choice of a global ordering is needed. *)

Section Three.
Context {F : Type}.
Definition Scope := F -> bool.
Definition Row := F -> bool.
Definition Report := Row -> Prop.

Definition Same (p : Scope) (a b : Row) : Prop :=
  forall i, p i = true -> a i = b i.
Definition Overlap (p q : Scope) (a b : Row) : Prop :=
  forall i, p i = true -> q i = true -> a i = b i.

(* Equality of the two projections, including support for EVERY row. *)
Definition Partners (p : Scope) (A : Report) (q : Scope) (B : Report) : Prop :=
  forall a, A a -> exists b, B b /\ Overlap p q a b.
Definition Match (p : Scope) (A : Report) (q : Scope) (B : Report) : Prop :=
  Partners p A q B /\ Partners q B p A.
Definition Local (p : Scope) (A : Report) (q : Scope) (B : Report)
                 (r : Scope) (C : Report) : Prop :=
  Match p A q B /\ Match q B r C /\ Match r C p A.
Definition Nonempty (A : Report) : Prop := exists a, A a.

Definition Fits (p : Scope) (A : Report) (w : Row) : Prop :=
  exists a, A a /\ Same p a w.
Definition Joint (p : Scope) (A : Report) (q : Scope) (B : Report)
                 (r : Scope) (C : Report) (w : Row) : Prop :=
  Fits p A w /\ Fits q B w /\ Fits r C w.
Definition Extends (p : Scope) (A : Report) (test : Row -> Prop) : Prop :=
  forall a, A a -> exists w, Same p a w /\ test w.
Definition Preserves (p : Scope) (A : Report) (q : Scope) (B : Report)
                     (r : Scope) (C : Report) : Prop :=
  let test := Joint p A q B r C in
  Extends p A test /\ Extends q B test /\ Extends r C test.

Definition Center (p q r : Scope) : Prop :=
  forall i, q i = true -> r i = true -> p i = true.
Definition Tree (p q r : Scope) : Prop :=
  Center p q r \/ Center q r p \/ Center r p q.
Definition Guaranteed (p q r : Scope) : Prop :=
  forall A B C, Nonempty A -> Nonempty B -> Nonempty C ->
    Local p A q B r C -> exists w, Joint p A q B r C w.
Definition Lossless (p q r : Scope) : Prop :=
  forall A B C, Local p A q B r C -> Preserves p A q B r C.

(* Try the first reviewer, then the second, with the third as the default. *)
Definition splice (p q : Scope) (a b c : Row) : Row :=
  fun i => if p i then a i else if q i then b i else c i.

Lemma splice_center (p q r : Scope) (a b c : Row) :
  Center p q r -> Overlap p q a b -> Overlap p r a c ->
  let w := splice p q a b c in Same p a w /\ Same q b w /\ Same r c w.
Proof.
  intros center ab ac. cbv zeta. unfold Same, splice.
  split.
  - intros i pi. rewrite pi. reflexivity.
  - split.
    + intros i qi. destruct (p i) eqn:pi.
      * symmetry. exact (ab i pi qi).
      * rewrite qi. reflexivity.
    + intros i ri. destruct (p i) eqn:pi.
      * symmetry. exact (ac i pi ri).
      * destruct (q i) eqn:qi.
        -- rewrite (center i qi ri) in pi. discriminate.
        -- reflexivity.
Qed.

Lemma flip_overlap p q a b : Overlap p q a b -> Overlap q p b a.
Proof. intros h i qi pi. symmetry. exact (h i pi qi). Qed.

Lemma realize p A q B r C a b c :
  Center p q r -> A a -> B b -> C c -> Overlap p q a b -> Overlap p r a c ->
  exists w, Joint p A q B r C w /\ Same p a w /\ Same q b w /\ Same r c w.
Proof.
  intros center aa bb cc ab ac.
  destruct (splice_center p q r a b c center ab ac) as [pa [qb rc]].
  exists (splice p q a b c). split.
  - split.
    + exists a. auto.
    + split. exists b. auto. exists c. auto.
  - auto.
Qed.

(* Start at ANY requested row. If it is on a leaf, first find its
   partner at the center. The opposite leaf can then be chosen freely
   among that center row's partners. *)
Lemma center_extends p A q B r C :
  Center p q r -> Local p A q B r C -> Preserves p A q B r C.
Proof.
  intros center [[pq qp] [_ [rp pr]]]. split.
  - intros a aa.
    destruct (pq a aa) as [b [bb ab]]. destruct (pr a aa) as [c [cc ac]].
    destruct (realize p A q B r C a b c center aa bb cc ab ac)
      as [w [ok [pa _]]]. exists w. auto.
  - split.
    + intros b bb.
      destruct (qp b bb) as [a [aa ba]]. destruct (pr a aa) as [c [cc ac]].
      destruct (realize p A q B r C a b c center aa bb cc (flip_overlap q p b a ba) ac)
        as [w [ok [_ [qb _]]]]. exists w. auto.
    + intros c cc.
      destruct (rp c cc) as [a [aa ca]]. destruct (pq a aa) as [b [bb ab]].
      destruct (realize p A q B r C a b c center aa bb cc ab (flip_overlap r p c a ca))
        as [w [ok [_ [_ rc]]]]. exists w. auto.
Qed.

Lemma rotate p A q B r C :
  Preserves q B r C p A -> Preserves p A q B r C.
Proof.
  intros [qb [rc pa]].
  assert (turn : forall S D, Extends S D (Joint q B r C p A) ->
                          Extends S D (Joint p A q B r C)).
  { intros S D E x dx. destruct (E x dx) as [w [sw [qw [rw pw]]]].
    exists w. split. exact sw. split. exact pw. auto. }
  split. apply turn, pa. split. apply turn, qb. apply turn, rc.
Qed.

Theorem tree_extends p q r : Tree p q r -> Lossless p q r.
Proof.
  intros [P | [Q | R]] A B C [ab [bc ca]].
  - apply center_extends. exact P. split. exact ab. auto.
  - apply rotate, center_extends. exact Q. split. exact bc. auto.
  - apply rotate, rotate, center_extends. exact R. split. exact ca. auto.
Qed.

Lemma lossless_guarantees p q r : Lossless p q r -> Guaranteed p q r.
Proof.
  intros allRows A B C [a aa] _ _ local.
  destruct (allRows A B C local) as [ext _].
  destruct (ext a aa) as [w [_ ok]]. now exists w.
Qed.

(* Failure needs three distinct fields. Incidence alone forces them
   distinct. Each belongs to exactly two reviewers, in cyclic order. *)
Definition Private (p q r : Scope) (x : F) : Prop :=
  p x = true /\ q x = true /\ r x = false.
Definition Triangle (p q r : Scope) : Prop :=
  exists x y z, Private p q r x /\ Private q r p y /\ Private r p q z.

(* One reviewer requires x = z, another x = y, the last y <> z.
   To match an arbitrary source row, fill every field outside its scope
   with the missing bit. This preserves even unrelated shared fields. *)
Definition EqualAt (x y : F) : Report := fun a => a x = a y.
Definition DifferAt (x y : F) : Report := fun a => a x <> a y.
Definition fill (p : Scope) (a : Row) (v : bool) : Row :=
  fun i => if p i then a i else v.
Lemma fill_agrees p q a v : Overlap p q a (fill p a v).
Proof. intros i pi _. unfold fill. rewrite pi. reflexivity. Qed.

Lemma to_equal p A q x y :
  p x = true -> p y = false ->
  Partners p A q (EqualAt x y) /\ Partners p A q (EqualAt y x).
Proof.
  intros px py. split.
  - intros a _. exists (fill p a (a x)). split.
    + unfold EqualAt, fill. rewrite px, py. reflexivity.
    + apply fill_agrees.
  - intros a _. exists (fill p a (a x)). split.
    + unfold EqualAt, fill. rewrite px, py. reflexivity.
    + apply fill_agrees.
Qed.

Lemma to_differ p A q x y :
  p x = true -> p y = false ->
  Partners p A q (DifferAt x y) /\ Partners p A q (DifferAt y x).
Proof.
  intros px py. split.
  - intros a _. exists (fill p a (negb (a x))). split.
    + unfold DifferAt, fill. rewrite px, py. destruct (a x); discriminate.
    + apply fill_agrees.
  - intros a _. exists (fill p a (negb (a x))). split.
    + unfold DifferAt, fill. rewrite px, py. destruct (a x); discriminate.
    + apply fill_agrees.
Qed.

Theorem obstruction p q r x y z :
  Private p q r x -> Private q r p y -> Private r p q z ->
  let A := EqualAt x z in let B := EqualAt x y in let C := DifferAt y z in
  Nonempty A /\ Nonempty B /\ Nonempty C /\ Local p A q B r C /\
  ~ (exists w, Joint p A q B r C w).
Proof.
  intros [px [qx rx]] [qy [ry py]] [rz [pz qz]] A B C.
  split. { exists (fun _ => true). reflexivity. }
  split. { exists (fun _ => true). reflexivity. }
  split. { exists p. unfold C, DifferAt. rewrite py, pz. discriminate. }
  split.
  - split.
    + split.
      * exact (proj1 (to_equal p A q x y px py)).
      * exact (proj1 (to_equal q B p x z qx qz)).
    + split.
      * split.
        -- exact (proj1 (to_differ q B r y z qy qz)).
        -- exact (proj2 (to_equal r C q y x ry rx)).
      * split.
        -- exact (proj2 (to_equal r C p z x rz rx)).
        -- exact (proj2 (to_differ p A r z y pz py)).
  - intros [w [[a [aa aw]] [[b [bb bw]] [c [cc cw]]]]].
    unfold A, EqualAt in aa. unfold B, EqualAt in bb.
    apply cc. rewrite (cw y ry), (cw z rz), <- (bw y qy), <- bb, (bw x qx).
    rewrite <- (aw x px), <- (aw z pz). exact aa.
Qed.

Theorem triangle_blocks p q r : Triangle p q r -> ~ Guaranteed p q r.
Proof.
  intros [x [y [z [X [Y Z]]]]] guarantee.
  destruct (obstruction p q r x y z X Y Z) as [na [nb [nc [local none]]]].
  exact (none (guarantee _ _ _ na nb nc local)).
Qed.

(* Only the converse needs a decision. A list covering shared fields
   suffices. Repetitions and extra fields are harmless; even an infinite
   set of unshared fields is fine. *)
Fixpoint Listed (i : F) (fields : list F) : Prop :=
  match fields with
  | nil => False
  | cons j rest => j = i \/ Listed i rest
  end.
Definition Covers (fields : list F) (p q : Scope) : Prop :=
  forall i, p i = true -> q i = true -> Listed i fields.
Definition Inventory (fields : list F) (p q r : Scope) : Prop :=
  Covers fields p q /\ Covers fields q r /\ Covers fields r p.

Lemma scan (fields : list F) (p q r : Scope) :
  (forall i, Listed i fields -> p i = true -> q i = true -> r i = true) \/
  (exists i, Private p q r i).
Proof.
  induction fields as [|i rest ih].
  - left. intros j IN. inversion IN.
  - destruct ih as [tail | hit]. 2: now right.
    assert (step : (p i = true -> q i = true -> r i = true) \/ Private p q r i).
    { unfold Private. destruct (p i), (q i), (r i); intuition discriminate. }
    destruct step as [ok | bad].
    + left. intros j [eq | mem].
      * now subst j.
      * exact (tail j mem).
    + right. now exists i.
Qed.

Lemma decide_center fields p q r :
  Covers fields p q -> Center r p q \/ (exists i, Private p q r i).
Proof.
  intros cover. destruct (scan fields p q r) as [allGood | hit].
  - left. intros i pi qi. exact (allGood i (cover i pi qi) pi qi).
  - now right.
Qed.

Theorem tree_or_triangle fields p q r :
  Inventory fields p q r -> Tree p q r \/ Triangle p q r.
Proof.
  intros [pq [qr rp]].
  destruct (decide_center fields p q r pq) as [R | [x X]].
  - left. right. now right.
  - destruct (decide_center fields q r p qr) as [P | [y Y]].
    + left. now left.
    + destruct (decide_center fields r p q rp) as [Q | [z Z]].
      * left. right. now left.
      * right. exists x, y, z. auto.
Qed.

(* At least one common draw for every supported, nonempty instance. *)
Theorem shape_law fields p q r :
  Inventory fields p q r -> (Guaranteed p q r <-> Tree p q r).
Proof.
  intros inv. split.
  - intros guarantee. destruct (tree_or_triangle fields p q r inv) as [tree | tri].
    + exact tree.
    + exfalso. exact (triangle_blocks p q r tri guarantee).
  - intros tree. exact (lossless_guarantees p q r (tree_extends p q r tree)).
Qed.

(* Exactly the same scope criterion gives the stronger guarantee that
   every individual local row participates in some common draw. *)
Theorem extension_law fields p q r :
  Inventory fields p q r -> (Lossless p q r <-> Tree p q r).
Proof.
  intros inv. split.
  - intros lossless.
    exact (proj1 (shape_law fields p q r inv) (lossless_guarantees p q r lossless)).
  - apply tree_extends.
Qed.

(* A bad shape admits an actual counterexample, not just a failed guarantee. *)
Theorem failure_law fields p q r :
  Inventory fields p q r ->
  ((exists A B C, Nonempty A /\ Nonempty B /\ Nonempty C /\
     Local p A q B r C /\ ~ (exists w, Joint p A q B r C w)) <-> Triangle p q r).
Proof.
  intros inv. split.
  - intros [A [B [C [na [nb [nc [local none]]]]]]].
    destruct (tree_or_triangle fields p q r inv) as [tree | tri].
    + exfalso. apply none.
      exact (proj2 (shape_law fields p q r inv) tree A B C na nb nc local).
    + exact tri.
  - intros [x [y [z [X [Y Z]]]]].
    exists (EqualAt x z), (EqualAt x y), (DifferAt y z).
    exact (obstruction p q r x y z X Y Z).
Qed.
End Three.

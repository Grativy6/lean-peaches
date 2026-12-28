From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Interval Position Routing.

Definition Panel := nat->nat->bool.
Definition allPanels (p:Panel->Prop) := forall f,p f.
Definition somePanel (p:Panel->Prop) := exists f,p f.
Definition recorded {T:Type} (P Q:list T->Prop) m n (f:Panel) :=
  forall t, t<n -> exists xs : list T, length xs=m /\ forall i, (f t i=true <-> success P Q xs i).
Definition distinguishes m a b n (f:Panel) :=
  forall i j, Band m a b i -> j<=m -> i<>j -> exists t, t<n /\ f t i<>f t j.
Definition passesPanel m n (f:Panel) (tag:nat->nat) :=
  forall i j, i<=m -> j<=m -> tag i=tag j -> forall t,t<n -> f t i=f t j.
Definition enough m a b n := Stretch m a b=0 \/ Spaces m a b<=n+n.
Definition slide m a b n : Panel :=
  fun t i => (a+t<=?i) && (i+b<=?m) && (i<?a+t+n).

Definition ChallengeLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n => allPanels (fun f =>
  implies (recorded P Q m n f) (implies (distinguishes m a b n f)
    (allMap (fun tag => iffP (passesPanel m n f tag) (knows P Q m tag))))))))
.

Definition FloorLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n => allPanels (fun f =>
  implies (recorded P Q m n f) (implies (distinguishes m a b n f)
     (implies (ltN zero (Stretch m a b)) (leN (Spaces m a b) (plusC n n))))))))
.

Definition SlideLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n =>
  implies (enough m a b n)
    (both (recorded P Q m n (slide m a b n)) (distinguishes m a b n (slide m a b n))))))
.

Definition PanelLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n =>
  iffP (somePanel (fun f => both (recorded P Q m n f) (distinguishes m a b n f)))
       (enough m a b n))))
.

Theorem challenge_law : ChallengeLaw.
Proof.
  intros T P Q a b p q m n f actual separate tag. split.
  - intro accepted. apply (proj2 (tag_law _ _ _ _ _ p q _ _)).
    intros i j here inRange same. destruct (Nat.eq_dec i j)as [e|e]. exact e.
    destruct (separate i j here inRange e)as [t [l diff]].
    assert (u : i+b<=m)by exact (proj2 here).
    exfalso. exact (diff (accepted i j ltac:(lia) inRange same t l)).
  - intros [g read] i j u v same t l.
    destruct (actual t l)as [xs [len view]].
    assert (e : f t i=true <-> f t j=true).
    { rewrite (view i),(view j),<-(read xs len i u),<-(read xs len j v),same. tauto. }
    destruct (f t i),(f t j);intuition congruence.
Qed.

Lemma select_each (r:nat) (p:nat->nat->Prop)
    (h:forall j,j<r -> exists x,p j x) :
    exists f:nat->nat, forall j,j<r -> p j (f j).
Proof.
  induction r as [|r ih].
  - exists (fun _=>0). intros. lia.
  - destruct (ih ltac:(intros;apply h;lia))as [g a].
    destruct (h r (Nat.lt_succ_diag_r _))as [x b].
    exists (fun k=>if Nat.eq_dec k r then x else g k).
    intros k hk. destruct (Nat.eq_dec k r)as [e|]. now subst. apply a. lia.
Qed.
Lemma turn {T} {P Q:list T->Prop} {a b m n}
    (p:Price P a) (q:Price Q b) {f:Panel} (actual:recorded P Q m n f)
    t (l:t<n) x y (order:x<y)
    (s:f t x<>f t (x+1)) (r:f t y<>f t (y+1)) : f t x<>f t y.
Proof.
  intro same. destruct (actual t l) as [xs [_ view]].
  assert (convex: forall i j k, i<=k -> k<=j ->
         f t i=true -> f t j=true -> f t k=true).
  { intros i j k u v g h. apply (proj2 (view k)).
    exact (between_law _ _ _ _ _ p q xs i j k (proj1 (view i) g) (proj1 (view j) h) (conj u v)). }
  destruct (f t x)eqn:val.
  - assert (z:f t y=true)by congruence.
    pose proof (convex x y (x+1) ltac:(lia) ltac:(lia) val z). congruence.
  - assert (hi:f t (x+1)=true)by(destruct (f t (x+1));congruence).
    assert (z:f t (y+1)=true)by(destruct (f t (y+1));congruence).
    pose proof (convex (x+1) (y+1) y ltac:(lia) ltac:(lia) hi z). congruence.
Qed.

Definition touch a i := a-1+i.
Definition edgeCode t (v:bool) := t+t+(if v then 1 else 0).
Lemma edge_diff x y u v (e:edgeCode x u=edgeCode y v) : x=y /\ u=v.
Proof. unfold edgeCode in e. destruct u,v;split;first [reflexivity|lia]. Qed.

Theorem floor_law : FloorLaw.
Proof.
  intros T P Q a b p q m n f actual sep active.
  pose proof (proj1 p)as pos. pose proof (proj1 q)as last.
  change (0<m+1-(a+b)) in active.
  assert (test : forall i, i<Spaces m a b -> exists t,t<n /\ f t (touch a i)<>f t (touch a i+1)).
  { intros i l. change (i<1+(m+1-(a+b)))in l. unfold touch.
    destruct (Nat.eq_dec i 0)as [e|e].
    - subst i. destruct (sep (a-1+0+1) (a-1+0) ltac:(unfold Band,both,leN,plusC;lia)
        ltac:(lia) ltac:(lia))as [t [ok diff]].
      exists t. split. exact ok. congruence.
    - apply sep. unfold Band,both,leN,plusC;lia. lia. lia. }
  destruct (select_each (Spaces m a b) (fun i t=> t<n /\ f t (touch a i)<>f t (touch a i+1)) test)
    as [which choice].
  apply (proj1 (capacity_law _ _)).
  exists (fun i=>edgeCode (which i) (f (which i) (touch a i))). split.
  - intros i h. pose proof (proj1 (choice i h))as l.
    unfold edgeCode,ltN,plusC. destruct (f (which i) (touch a i));lia.
  - apply (proj2 (label_law _ _)). intros i j hi hj same.
    destruct (edge_diff _ _ _ _ same)as [eq e].
    destruct (choice i hi)as [l x]. pose proof (proj2 (choice j hj))as y.
    rewrite <-eq in e,y.
    assert (low:~i<j)by(intro;exact (turn p q actual _ l (touch a i) (touch a j) ltac:(unfold touch;lia) x y e)).
    assert (high:~j<i)by(intro;exact (turn p q actual _ l (touch a j) (touch a i) ltac:(unfold touch;lia) y x (eq_sym e))).
    unfold eqN. lia.
Qed.

Lemma slide_true m a b n t i :
    slide m a b n t i=true <-> a+t<=i /\ i+b<=m /\ i<a+t+n.
Proof.
  unfold slide. rewrite !andb_true_iff,!Nat.leb_le,Nat.ltb_lt. tauto.
Qed.
Lemma slide_false m a b n t i :
    slide m a b n t i=false <-> ~(a+t<=i /\ i+b<=m /\ i<a+t+n).
Proof. rewrite <-slide_true. destruct (slide m a b n t i);intuition congruence. Qed.
Lemma slide_real {T} {P Q:list T->Prop} {a b}
    (p:Price P a) (q:Price Q b) m n : recorded P Q m n (slide m a b n).
Proof.
  intros t l. destruct (le_dec (a+t+b) m)as [e|e].
  - destruct (window p q m (a+t) (Nat.min (m-b) (a+t+n-1))
      ltac:(lia) ltac:(lia) ltac:(lia))as [xs [len res]].
    exists xs. split. exact len. intro i. rewrite res,slide_true. lia.
  - destruct (blank_law _ _ _ _ _ p q m)as [xs [len no]].
    exists xs. split. exact len. intro i. rewrite slide_true. split. lia.
    intro h. exfalso. exact (no i h).
Qed.

Lemma slide_separates a b m n (h:enough m a b n) :
    distinguishes m a b n (slide m a b n).
Proof.
  unfold enough,Stretch,Spaces,plusC,minusC,one in h.
  assert (earlier : forall i j,a<=i -> j+b<=m -> i<j ->
      exists t,t<n /\ slide m a b n t i<>slide m a b n t j).
  { intros i j li u l. destruct (lt_dec j (a+n))as [e|e].
    - exists (j-a). split. lia.
      rewrite (proj2 (slide_false m a b n (j-a) i) ltac:(lia)),
        (proj2 (slide_true m a b n (j-a) j) ltac:(lia)). discriminate.
    - exists (i+1-(a+n)). split. lia.
      rewrite (proj2 (slide_true m a b n (i+1-(a+n)) i) ltac:(lia)),
        (proj2 (slide_false m a b n (i+1-(a+n)) j) ltac:(lia)). discriminate. }
  intros i j hi _ diff. change (a<=i /\ i+b<=m)in hi.
  destruct (part2 m b a j)as [e|e].
  - destruct (lt_dec i j)as [small|].
    + exact (earlier i j (proj1 hi) (proj2 e) small).
    + destruct (earlier j i (proj1 e) (proj2 hi) ltac:(lia)) as [t [l d]].
      exists t. split. exact l. congruence.
  - exists (i+1-(a+n)). split. lia.
    rewrite (proj2 (slide_true m a b n (i+1-(a+n)) i) ltac:(lia)),
      (proj2 (slide_false m a b n (i+1-(a+n)) j) ltac:(lia)). discriminate.
Qed.

Theorem slide_law : SlideLaw.
Proof.
  intros T P Q a b p q m n h.
  exact (conj (slide_real p q m n) (slide_separates _ _ _ _ h)).
Qed.
Theorem panel_law : PanelLaw.
Proof.
  intros T P Q a b p q m n. split.
  - intros [f [record sep]].
    destruct (Nat.eq_dec (Stretch m a b) 0) as [e|e]. now left.
    right. exact (floor_law _ _ _ _ _ p q m n f record sep ltac:(unfold ltN,zero;lia)).
  - intro h. exists (slide m a b n). exact (slide_law _ _ _ _ _ p q m n h).
Qed.

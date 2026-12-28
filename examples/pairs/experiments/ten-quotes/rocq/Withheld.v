From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems Shortest.

Definition before (i k : nat) := i <? k.
Definition selectBit (b x y : bool) := if b then x else y.
Fixpoint clean (t : nat) (row : nat -> bool) : bool :=
  match t with 0 => true | S k => andb (clean k row) (negb (row k)) end.

Definition Cost : nat -> nat -> Menu -> nat -> Prop :=
fun t m d r => someMap (fun w => Minimum t m r d w)
.

Definition Public : nat -> Menu -> Menu :=
fun h d i x => andB (notB (sameN x h)) (d i x)
.

Definition Same : nat -> nat -> nat -> Menu -> Menu -> Prop :=
fun t m h d e => allN (fun i => allN (fun x =>
  implies (ltN i m) (implies (ltN x t)
    (implies (neN x h) (eqB (d i x) (e i x))))))
.

Definition Extends : nat -> nat -> Menu -> Menu -> Prop :=
fun t m d e => allN (fun i => allN (fun x =>
  implies (ltN i m) (implies (ltN x t)
    (implies (Miss d i x) (Miss e i x)))))
.

Definition OpenAt : nat -> nat -> Menu -> nat -> bool :=
fun t h d i => clean t (Public h d i)
.

Definition Peak : nat -> nat -> Menu -> Menu :=
fun t h d i x => selectBit (sameN x h) (OpenAt t h d i) (d i x)
.

Definition Raise : nat -> Menu -> nat -> Menu :=
fun h d b i x => orB (d i x) (andB (before i b) (sameN x h))
.

Definition Possible : nat -> nat -> nat -> Menu -> nat -> Prop :=
fun t m h d r => someMenu (fun e => both (Same t m h d e) (Cost t m e r))
.

Definition MayMatch : nat -> nat -> nat -> Menu -> Prop :=
fun t m h d => someMenu (fun e => both (Same t m h d e) (Whole t m e))
.

Definition Outcome : nat -> nat -> nat -> nat -> nat -> Prop :=
fun t m h r s => someMenu (fun d =>
  both (Cost t m d r) (Cost t m (Public h d) s))
.

Definition Fan : nat -> Menu :=
fun s i x => sameN x (successor (least i (minusOne s)))
.

Definition FindLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d =>
  iffP (deny (Whole t m d)) (someN (Cost t m d)))))
.

Definition BoundLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allN (fun r =>
  implies (Cost t m d r) (both (leN r t) (both (leN r m) (iffP (eqN r zero) (eqN m zero))))))))
.

Definition CompareLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allMenu (fun e => allN (fun r => allN (fun s =>
  implies (Extends t m d e) (implies (Cost t m d r) (implies (Cost t m e s) (leN s r)))))))))
.

Definition OpenLaw : Prop :=
allN (fun t => allN (fun h => allMenu (fun d => allN (fun i =>
  iffP (eqB (OpenAt t h d i) lit)
    (allN (fun x => implies (ltN x t) (implies (neN x h) (eqB (d i x) off))))))))
.

Definition MatchLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d =>
  iffP (MayMatch t m h d) (Whole t m (Public h d))))))
.

Definition LossLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d =>
  implies (ltN h t) (implies (deny (Whole t m d))
    (iffP (Whole t m (Public h d)) (someN (fun i => both (ltN i m) (OnlyHere t d i h)))))))))
.

Definition PeakLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d =>
  implies (ltN h t)
    (both (Same t m h d (Peak t h d))
      (both (deny (Whole t m (Peak t h d)))
        (allMenu (fun e => implies (Same t m h d e) (implies (deny (Whole t m e))
          (Extends t m (Peak t h d) e))))))))))
.

Definition StepLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d => allN (fun b =>
  allN (fun r => allN (fun s => implies (ltN b m)
    (implies (Cost t m (Raise h d b) r) (implies (Cost t m (Raise h d (successor b)) s)
      (both (leN s r) (leN r (successor s))))))))))))
.

Definition FillLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d => allN (fun s => allN (fun r =>
  implies (ltN h t) (implies (Cost t m d s) (implies (ltN zero r) (implies (leN r s)
    (someN (fun b => both (leN b m) (Cost t m (Raise h d b) r))))))))))))
.

Definition IntervalLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d =>
  implies (ltN h t) (implies (ltN zero m)
    (someN (fun u => both (Cost t m (Peak t h d) u)
      (allN (fun r => iffP (Possible t m h d r) (both (ltN zero r) (leN r u)))))))))))
.

Definition StableLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d => allN (fun s =>
  implies (ltN h t) (implies (Cost t m (Public h d) s)
    (both (ltN s t) (Cost t m (Peak t h d) s))))))))
.

Definition FanLaw : Prop :=
allN (fun t => allN (fun m => allN (fun s => implies (ltN zero s)
  (implies (leN s m) (implies (ltN s t) (Cost t m (Public zero (Fan s)) s))))))
.

Definition TravelLaw : Prop :=
allN (fun t => allN (fun m => allN (fun r => allN (fun s =>
  implies (ltN zero m)
    (iffP (Outcome t m zero r s)
      (both (ltN zero r) (both (leN r s) (both (leN s m) (ltN s t)))))))))
.

Definition EmptyLaw : Prop :=
allN (fun t => allMenu (fun d => Cost t zero d zero))
.

Lemma table_cases n (P Q : nat -> Prop) (f : forall i, P i \/ Q i) :
    (forall i,i<n -> P i) \/ (exists i,i<n /\ Q i).
Proof.
  induction n as [|k ih].
  - left. intros i h. lia.
  - destruct ih as [all|[x [a b]]].
    + destruct (f k) as [p|q].
      * left. intros i h. destruct (Nat.eq_dec i k);[now subst i|apply all;lia].
      * right. exists k. split;[lia|exact q].
    + right. exists x. split;[lia|assumption].
Qed.

Lemma use_quote m p :
    (exists i,Available m p i) \/ (forall i,~ Available m p i).
Proof.
  destruct (finite_search m (fun i => p i=true) (fun i => Bool.bool_dec _ _))
    as [[i [hi yes]]|no].
  - left. exists i. exact (conj hi yes).
  - right. intros i [hi u]. exact (no _ hi u).
Qed.

Lemma extend_failure t m k d p x w (hx : x<t)
    (f : forall i, Available m (After d p x) i -> Hit t k d w i) :
    forall i, Available m p i -> Hit t (S k) d (Prepend x w) i.
Proof.
  intros i v. destruct (d i x) eqn:u.
  - exists 0. split;[unfold ltN;lia|]. exact (conj hx u).
  - destruct (f i (proj2 (after_law _ _ _ _ _) (conj v u))) as [l [hl a]].
    exists (S l). split;[unfold ltN in *;lia|].
    assert (e : Prepend x w (S l)=w l).
    { unfold Prepend,sameN,zero,choose,minusOne,subtract,one. cbn. now rewrite Nat.sub_0_r. }
    rewrite e. assumption.
Qed.

Lemma resolve t m k d p :
    Safe t m k d p \/ exists w,forall i,Available m p i -> Hit t k d w i.
Proof.
  revert p. induction k as [|k ih];intro p.
  - destruct (use_quote m p) as [row|none].
    + left. exact (proj2 (base_law _ _ _ _) row).
    + right. exists (fun _ => 0). intros i a. exact (False_rect _ (none i a)).
  - destruct (use_quote m p) as [[i available]|none].
    + destruct (table_cases t (fun x => Safe t m k d (After d p x))
        (fun x => exists w,forall j,Available m (After d p x) j -> Hit t k d w j)
        (fun x => ih (After d p x))) as [every|[x [hx [w bad]]]].
      * left. apply (proj2 (step_law t m k d p i available)). split;[assumption|].
        intros x h _. exact (every x h).
      * right. exists (Prepend x w). exact (extend_failure _ _ _ _ _ _ _ hx bad).
    + right. exists (fun _ => 0). intros i a. exact (False_rect _ (none i a)).
Qed.

Lemma no_quote t m d k (c : Cost t m d k) : ~Whole t m d.
Proof.
  destruct c as [w [a _]]. intros [i [h f]].
  destruct (a _ h) as [j [_ [l x]]]. specialize (f _ l).
  unfold Miss,eqB,lit in x. unfold eqB,off in f. congruence.
Qed.

Lemma minimize t m d k w (e : Exposes t m k d w) : exists r, Cost t m d r.
Proof.
  revert w e. induction k as [|k ih];intros w e.
  - exists 0,w. split;[exact e|]. intros q _ _. unfold leN. lia.
  - destruct (resolve t m k d Start) as [good|[v fail]].
    + exists (S k),w. apply (proj2 (positive_law _ _ _ _ _)). exact (conj e good).
    + apply (ih v). intros i hi. exact (fail _ (conj hi eq_refl)).
Qed.

Theorem find_law : FindLaw.
Proof.
  intros t m d. split.
  - intro no. apply (minimize t m d t (fun i=>i)).
    intros i hi. destruct (proj1 (whole_law _ _ _) no i hi) as [x [h e]].
    exists x. exact (conj h (conj h e)).
  - intros [r c]. exact (no_quote _ _ _ _ c).
Qed.

Theorem bound_law : BoundLaw.
Proof.
  intros t m d r c. pose proof (no_quote _ _ _ _ c) as no.
  destruct c as [w z]. destruct r as [|r].
  - pose proof (proj1 (Shortest.empty_law _ _ _ _) z) as e.
    unfold both,leN,iffP,eqN,zero in *. lia.
  - pose proof (proj2 (proj1 (positive_law _ _ _ _ _) z)) as u.
    assert (a : Gap t m r d) by exact (conj (proj1 (start_law _ _ _ _) u) no).
    pose proof (item_law _ _ _ _ a) as lt. pose proof (quote_law _ _ _ _ a) as lm.
    unfold ltN in lt,lm. unfold both,leN,iffP,eqN,zero. lia.
Qed.

Lemma enlarge t m d e k w (a : Extends t m d e) (h : Exposes t m k d w) :
    Exposes t m k e w.
Proof.
  intros i hi. destruct (h i hi) as [b [hb [x z]]].
  exists b. exact (conj hb (conj x (a _ _ hi x z))).
Qed.

Theorem compare_law : CompareLaw.
Proof.
  intros t m d e r s a [w [f _]] [v [_ lim]].
  exact (lim r w (enlarge _ _ _ _ _ _ a f)).
Qed.

Lemma clean_iff t row : clean t row=true <-> forall x,x<t -> row x=false.
Proof.
  induction t as [|t ih].
  - split;[intros _ x hx;lia|reflexivity].
  - cbn [clean]. rewrite Bool.andb_true_iff,Bool.negb_true_iff,ih.
    split.
    + intros [f g] x l. destruct (Nat.eq_dec x t);[congruence|apply f;lia].
    + intro all. split;[intros;apply all;lia|apply all;lia].
Qed.

Lemma kept h d i x (a : x<>h) : Public h d i x=d i x.
Proof. unfold Public,andB,notB,sameN. now rewrite (proj2 (Nat.eqb_neq _ _) a). Qed.

Lemma blank h d i : Public h d i h=false.
Proof. unfold Public,andB,notB,sameN. now rewrite Nat.eqb_refl. Qed.

Theorem open_law : OpenLaw.
Proof.
  intros t h d i. unfold iffP,eqB,OpenAt,lit.
  rewrite clean_iff. split.
  - intros f x hx ne. rewrite <- (kept h d i x ne). exact (f _ hx).
  - intros f x hx. destruct (Nat.eq_dec x h) as [e|e].
    + subst x. apply blank.
    + rewrite kept by assumption. exact (f _ hx e).
Qed.

Lemma same_public t m h d : Same t m h d (Public h d).
Proof. intros i x _ _ ne. exact (eq_sym (kept h d i x ne)). Qed.

Lemma extends_from t m h d e (s : Same t m h d e) : Extends t m (Public h d) e.
Proof.
  intros i x hi hx v. unfold Miss,eqB in v.
  destruct (Nat.eq_dec x h) as [u|u].
  - subst x. rewrite blank in v. discriminate.
  - rewrite kept in v by assumption.
    exact (eq_trans (eq_sym (s i x hi hx u)) v).
Qed.

Theorem match_law : MatchLaw.
Proof.
  intros t m h d. split.
  - intros [e [a [i [hi c]]]]. exists i. split;[assumption|].
    intros x hx. unfold eqB,off. destruct (Nat.eq_dec x h) as [u|u].
    + subst x. apply blank.
    + rewrite kept by assumption. exact (eq_trans (a _ _ hi hx u) (c _ hx)).
  - intro w. exists (Public h d). exact (conj (same_public _ _ _ _) w).
Qed.

Theorem loss_law : LossLaw.
Proof.
  intros t m h d _ no. split.
  - intros [i [hi c]].
    assert (only : forall x,x<t -> Miss d i x -> x=h).
    { intros x hx u. destruct (Nat.eq_dec x h) as [p|p];[exact p|].
      specialize (c _ hx). rewrite kept in c by assumption.
      unfold Miss,eqB,lit in u. unfold eqB,off in c. congruence. }
    destruct (proj1 (whole_law _ _ _) no i hi) as [x [hx u]].
    rewrite (only _ hx u) in u. exists i. exact (conj hi (conj u only)).
  - intros [i [hi [_ only]]]. exists i. split;[assumption|].
    intros x hx. unfold eqB,off. destruct (Nat.eq_dec x h) as [e|e].
    + subst x. apply blank.
    + rewrite kept by assumption. destruct (d i x) eqn:z;[|reflexivity].
      exact (False_rect _ (e (only _ hx z))).
Qed.

Lemma peak_here t h d i : Peak t h d i h=OpenAt t h d i.
Proof. unfold Peak,selectBit,sameN. now rewrite Nat.eqb_refl. Qed.

Lemma peak_away t h d i x (ne : x<>h) : Peak t h d i x=d i x.
Proof. unfold Peak,selectBit,sameN. now rewrite (proj2 (Nat.eqb_neq _ _) ne). Qed.

Theorem peak_law : PeakLaw.
Proof.
  intros t m h d valid. split;[intros i x _ _ ne;exact (eq_sym (peak_away t _ _ _ _ ne))|].
  split.
  - intros [i [_ a]].
    assert (o : OpenAt t h d i=true).
    { apply (proj2 (open_law _ _ _ _)). intros x hx ne.
      exact (eq_trans (eq_sym (peak_away _ _ _ _ _ ne)) (a _ hx)). }
    specialize (a h valid). rewrite peak_here,o in a. discriminate.
  - intros e same no i x hi hx v. unfold Miss,eqB in v.
    destruct (Nat.eq_dec x h) as [p|p].
    + subst x. rewrite peak_here in v.
      destruct (proj1 (whole_law _ _ _) no i hi) as [j [hj u]].
      destruct (Nat.eq_dec j h) as [z|z];[now subst j|].
      pose proof (proj1 (open_law _ _ _ _) v j hj z) as a.
      rewrite (same _ _ hi hj z) in a.
      unfold Miss,eqB,lit in u. unfold eqB,off in a. congruence.
    + rewrite peak_away in v by assumption.
      exact (eq_trans (eq_sym (same _ _ hi hx p)) v).
Qed.

Lemma carry h d j i x (v : Miss d i x) : Miss (Raise h d j) i x.
Proof. unfold Miss,eqB,lit,Raise,orB in *. now rewrite v. Qed.

Lemma fixed h d b i x (ne : i<>b) : Raise h d (S b) i x=Raise h d b i x.
Proof.
  unfold Raise,before. destruct (Nat.ltb_spec0 i (S b)),(Nat.ltb_spec0 i b);
    first [reflexivity|lia].
Qed.

Lemma grows t m h d b : Extends t m (Raise h d b) (Raise h d (S b)).
Proof.
  intros i x _ _ v. unfold Miss,eqB.
  destruct (Nat.eq_dec i b) as [z|z].
  - subst i. apply carry. unfold Miss,eqB,lit,Raise,orB,andB,before in v.
    rewrite Nat.ltb_irrefl,Bool.orb_false_r in v. exact v.
  - rewrite fixed by assumption. assumption.
Qed.

Theorem step_law : StepLaw.
Proof.
  intros t m h d b r s hb u v. split.
  - exact (compare_law _ _ _ _ _ _ (grows _ _ _ _ _) u v).
  - destruct (proj1 (whole_law _ _ _) (no_quote _ _ _ _ u) b hb) as [x [hx z]].
    destruct u as [_ [_ lim]]. destruct v as [w [cover _]].
    apply (lim (S s) (Prepend x w)).
    intros i hi. destruct (Nat.eq_dec i b) as [eq|ne].
    + subst i. exists 0. split;[unfold ltN;lia|]. exact (conj hx z).
    + destruct (cover i hi) as [j [hj [l f]]].
      unfold Miss,eqB,successor in f. rewrite fixed in f by assumption.
      exists (S j). split;[unfold ltN in *;lia|].
      assert (e : Prepend x w (S j)=w j).
      { unfold Prepend,choose,sameN,zero,minusOne,subtract,one. cbn. now rewrite Nat.sub_0_r. }
      rewrite e. exact (conj l f).
Qed.

Lemma price_pos t m d r (hm : 0<m) (c : Cost t m d r) : 0<r.
Proof.
  pose proof (proj2 (proj2 (bound_law _ _ _ _ c))) as q.
  unfold iffP,eqN,zero in q. lia.
Qed.

Lemma no_after t m d k (c : Cost t m d k) h j : ~Whole t m (Raise h d j).
Proof.
  apply (proj2 (whole_law _ _ _)). intros i hi.
  destruct (proj1 (whole_law _ _ _) (no_quote _ _ _ _ c) _ hi) as [x [hx v]].
  exists x. exact (conj hx (carry _ _ _ _ _ v)).
Qed.

Lemma equal_cost t m d e r (f : Extends t m d e) (g : Extends t m e d) (p : Cost t m d r) :
  Cost t m e r.
Proof.
  destruct p as [w [b z]]. exists w. split;[exact (enlarge _ _ _ _ _ _ f b)|].
  intros q v x. exact (z _ _ (enlarge _ _ _ _ _ _ g x)).
Qed.

Theorem fill_law : FillLaw.
Proof.
  intros t m h d s r ht c pos le. change (0<r) in pos. change (r<=s) in le.
  set (goal:=exists b,b<=m /\ Cost t m (Raise h d b) r).
  assert (path : forall j,j<=m -> goal \/ exists v,Cost t m (Raise h d j) v /\ r<=v).
  { induction j as [|j ih]; intro lim.
    - right. exists s. split;[|exact le].
      refine (equal_cost t m d _ s _ _ c).
      + intros i x _ _ v. exact (carry _ _ _ _ _ v).
      + intros i x _ _ v. unfold Miss,Raise,eqB,before,orB,andB in v.
        rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_0_l i)), Bool.orb_false_r in v. exact v.
    - destruct (ih ltac:(lia)) as [yes|[v [p lv]]];[now left|].
      destruct (Nat.eq_dec r v) as [e|ne].
      + left. subst v. exists j. split;[lia|exact p].
      + destruct (proj1 (find_law _ _ _) (no_after _ _ _ _ c h (S j))) as [u a].
        pose proof (proj2 (step_law _ _ _ _ _ _ _ lim p a)) as b.
        unfold leN,successor in b. right. exists u. split;[assumption|lia]. }
  destruct (path m (Nat.le_refl _)) as [yes|[v [p lv]]];[exact yes|].
  assert (e : Exposes t m 1 (Raise h d m) (fun _=>h)).
  { intros i hi. exists 0. split;[unfold ltN;lia|]. split;[assumption|].
    unfold Miss,eqB,lit,Raise,orB,andB,before,sameN.
    now rewrite (proj2 (Nat.ltb_lt _ _) hi),Nat.eqb_refl,Bool.orb_true_r. }
  assert (v<=1) by (destruct p as [_ [_ z]];exact (z _ _ e)).
  replace r with v by lia. exists m. split;[apply Nat.le_refl|assumption].
Qed.

Lemma away h d b i x (ne : x<>h) : Raise h d b i x=d i x.
Proof.
  unfold Raise,sameN,orB,andB. rewrite (proj2 (Nat.eqb_neq _ _) ne).
  now rewrite Bool.andb_false_r,Bool.orb_false_r.
Qed.

Theorem interval_law : IntervalLaw.
Proof.
  intros t m h d ht hm. destruct (peak_law t m h d ht) as [same [bad least]].
  destruct (proj1 (find_law _ _ _) bad) as [u c]. exists u. split;[assumption|].
  intro r. split.
  - intros [e [a p]]. split;[exact (price_pos t m e r hm p)|].
    exact (compare_law _ _ _ _ _ _ (least e a (no_quote _ _ _ _ p)) c p).
  - intros [pos le].
    destruct (fill_law _ _ _ _ _ _ ht c pos le) as [b [_ a]].
    exists (Raise h (Peak t h d) b). split;[|assumption].
    intros i x hi hx ne. exact (eq_trans (same _ _ hi hx ne) (eq_sym (away _ _ _ _ _ ne))).
Qed.

Lemma public_cost t m h d e s (a : Same t m h d e)
    (c : Cost t m (Public h d) s) : Cost t m (Public h e) s.
Proof.
  refine (equal_cost _ _ _ _ _ _ _ c).
  - apply (extends_from _ _ h).
    intros i x hi hx ne. exact (eq_trans (a _ _ hi hx ne) (eq_sym (kept _ _ _ _ ne))).
  - apply (extends_from _ _ h).
    intros i x hi hx ne. exact (eq_trans (eq_sym (a _ _ hi hx ne)) (eq_sym (kept _ _ _ _ ne))).
Qed.

Theorem stable_law : StableLaw.
Proof.
  intros t m h d s ht c.
  pose proof (proj1 (whole_law _ _ _) (no_quote _ _ _ _ c)) as dirty. split.
  - destruct t as [|k];[unfold ltN in ht;lia|].
    assert (cert : Exposes (S k) m k (Public h d) (Omit k h)).
    { intros i hi. destruct (dirty _ hi) as [x [hx v]].
      assert (diff : x<>h).
      { intro e. subst x. unfold Miss,eqB in v. rewrite blank in v. discriminate. }
      destruct (omit_one k _ _ hx ht diff) as [j [hj u]].
      exists j. split;[assumption|]. rewrite u. exact (conj hx v). }
    destruct c as [_ [_ z]]. specialize (z _ _ cert).
    unfold ltN,leN in *. lia.
  - refine (equal_cost _ _ _ _ _ _ _ c).
    + exact (extends_from _ _ _ _ _ (proj1 (peak_law t m h d ht))).
    + intros i x hi hx u. unfold Miss,eqB in u.
      destruct (Nat.eq_dec x h) as [e|e].
      * subst x. rewrite peak_here in u.
        destruct (dirty i hi) as [a [ha f]].
        pose proof (proj1 (clean_iff t (Public h d i)) u a ha) as g.
        unfold Miss,eqB,lit in f. congruence.
      * rewrite peak_away in u by assumption.
        unfold Miss,eqB. now rewrite kept by assumption.
Qed.

Lemma fan_flag s i x :
    Miss (Public zero (Fan s)) i x <-> x=Nat.min i (s-1)+1.
Proof.
  unfold Miss,eqB,lit,zero. destruct (Nat.eq_dec x 0).
  - subst x. rewrite blank. split;[discriminate|lia].
  - rewrite kept by assumption. unfold Fan,least,minusOne,subtract,successor,one,sameN.
    rewrite Nat.eqb_eq. lia.
Qed.

Theorem fan_law : FanLaw.
Proof.
  intros t m s pos hm ht. change (0<s) in pos. change (s<=m) in hm. change (s<t) in ht.
  set (d:=Public zero (Fan s)).
  assert (sep : Apart t s d).
  { intros i j x hi hj _ a b. apply fan_flag in a. apply fan_flag in b.
    unfold ltN in hi,hj. unfold eqN. lia. }
  exists (fun a=>a+1). split.
  - intros i _. exists (Nat.min i (s-1)). split;[unfold ltN;lia|].
    split;[unfold ltN;lia|]. apply fan_flag. reflexivity.
  - intros q w e. destruct (le_lt_dec s q) as [l|l];[exact l|].
    destruct (disjoint_law t s q d l sep w) as [i [hi f]].
    destruct (e i (Nat.lt_le_trans i s m hi hm)) as [b [hb [x u]]].
    specialize (f b hb x). unfold eqB,off in f. unfold Miss,eqB,lit in u. congruence.
Qed.

Theorem travel_law : TravelLaw.
Proof.
  intros t m r s hm. split.
  - intros [d [x y]].
    pose proof (price_pos t m d r hm x) as pos.
    pose proof (proj1 (bound_law _ _ _ _ x)) as bound.
    assert (ht : 0<t) by (unfold leN in bound;lia).
    assert (e : Extends t m (Public zero d) d).
    { apply extends_from. intros. unfold Same,allN,implies,eqB. intros. reflexivity. }
    split;[exact pos|]. split;[exact (compare_law _ _ _ _ _ _ e y x)|].
    exact (conj (proj1 (proj2 (bound_law _ _ _ _ y))) (proj1 (stable_law _ _ _ _ _ ht y))).
  - intros [pos [le [h ht]]].
    assert (a : 0<s) by (unfold ltN,leN,zero in *;lia).
    pose proof (fan_law t m s a h ht) as c.
    assert (y : 0<t) by (unfold ltN in ht;lia).
    pose proof (proj2 (stable_law t m zero _ _ y c)) as e.
    destruct (fill_law _ _ _ _ _ _ y e pos le) as [j [_ p]].
    exists (Raise zero (Peak t zero (Fan s)) j). split;[exact p|].
    refine (public_cost _ _ _ _ _ _ _ c).
    intros i z _ _ nz. exact (eq_sym (eq_trans (away _ _ _ _ _ nz) (peak_away _ _ _ _ _ nz))).
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  intros t d. exists (fun x=>x).
  apply (proj2 (Shortest.empty_law _ _ _ _)). reflexivity.
Qed.

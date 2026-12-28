From Stdlib Require Import Arith Lia Bool List.
Import ListNotations.
Require Import RunNames LineItems.
Require TwoMore.

Definition Row := list nat.
Definition Book := list Row.
Definition allRows (p : Row -> Prop) := forall r,p r.
Definition mem (e : Row) (v : Book) := In e v.
Definition distinct (v : Book) := NoDup v.
Definition size (v : Book) := length v.
Definition width (r : Row) := length r.
Definition front (r : Row) := hd 0 r.
Definition atBin (r : Row) (i : nat) := nth i r 0.
Definition mass (r : Row) := list_sum r.
Definition fill (n : nat) := repeat 1 n.
Definition lessHead (x : nat) (r : Row) : Row :=
  match r with [] => [] | a::s => (a-x)::s end.
Definition up (r : Row) : Row :=
  match r with [] => [] | e::t => S e::t end.

Fixpoint valid (l e : Row) {struct e} : Prop :=
  match l,e with
  | [],[] => True
  | a::r,x::t => x<=a /\ x<=front r /\ valid (lessHead x r) t
  | _,_ => False end.

Fixpoint block (l : Row) : Prop :=
  match l with
  | [] => True
  | a::r => block r /\ (a=0 \/ (a=1 /\ (mass r=0 \/ front r=1))) end.

Definition enabled a r q :=
  ((0 <? a) && (0 <? front r) && negb (q =? 1))%bool.

Definition leaf (q : nat) : Book := if q<=?1 then [[]] else [].

Fixpoint book (fuel : nat) (l : Row) (q : nat) : Book :=
  match fuel,l with
  | 0,_ => leaf q
  | S _,[] => leaf q
  | S h,a::r =>
    map (cons 0) (book h r q) ++
    (if enabled a r q then map up (book h ((a-1)::lessHead 1 r) (q-1)) else [])
  end.

Fixpoint binom (m j : nat) {struct m} : nat :=
  match m,j with
  | 0,0 => 1 | 0,S _ => 0 | S _,0 => 1
  | S n,S k => binom n (S k) + binom n k end.

Fixpoint fib (m : nat) : nat :=
  match m with
  | 0 => 1 | S n => match n with 0 => 1 | S k => fib n + fib k end end.

Definition bound (m q : nat) :=
  match q with 0 => fib m | S j => binom (m-j) j end.

Definition chart (r : Row) (i : nat) := atBin r i.
Definition shifts (e : Row) (j : nat) :=
  match j with 0 => 0 | S i => atBin e i end.
Definition stock (n : nat) (a b : View) := map (TwoMore.Room n a b) (seq 0 n).
Definition eqRow (e d : Row) := e=d.
Definition extract (n : nat) (z : View) := map (fun i => z (S i)) (seq 0 n).
Definition page (v : Book) (i : nat) := nth i v [].
Definition someRows (p : Row -> Prop) := exists r,p r.
Definition carry (c : nat) (e : Row) (i : nat) := match i with 0 => c | S j => atBin e j end.

Definition Space : Row -> nat :=
fun r => addN (mass r) (width r)
.

Definition Catalog : Row -> nat -> Book :=
fun r q => book (Space r) r q
.

Definition Count : Row -> nat -> nat :=
fun r q => size (Catalog r q)
.

Definition Admits : Row -> nat -> Row -> Prop :=
fun r q e => both (valid r e) (either (eqN q zero) (eqN q (successor (mass e))))
.

Definition Taggable : Row -> nat -> nat -> Prop :=
fun r q w => CanLabel (Count r q) (power w)
.

Definition Whole : Row -> nat :=
fun r => Count r zero
.

Definition Slice : Row -> nat -> nat :=
fun r j => Count r (successor j)
.

Definition Named : nat -> View -> View -> Row -> View :=
fun n a b e => TwoMore.Lift n a b (shifts e)
.

Definition Matches : nat -> View -> View -> Prop :=
fun n f g => allN (fun i => implies (leN i n) (eqN (f i) (g i)))
.

Definition SameTotal : nat -> View -> View -> nat -> View -> Prop :=
fun n a b q f => either (eqN q zero) (someN (fun j => both (eqN q (successor j))
  (eqN (TwoMore.Amount n f) (addN (TwoMore.Low n a b) j))))
.

Definition ListingLaw : Prop :=
allRows (fun r => allN (fun q => allRows (fun e =>
  iffP (mem e (Catalog r q)) (Admits r q e))))
.

Definition DistinctLaw : Prop :=
allRows (fun r => allN (fun q =>
  distinct (Catalog r q)))
.

Definition CeilingLaw : Prop :=
allRows (fun r => allN (fun q =>
  leN (Count r q) (bound (mass r) q)))
.

Definition AchieveLaw : Prop :=
allRows (fun r => allN (fun q =>
  implies (block r) (eqN (Count r q) (bound (mass r) q))))
.

Definition EqualityLaw : Prop :=
allRows (fun r =>
  iffP (eqN (Whole r) (fib (mass r))) (block r))
.

Definition FibonacciLaw : Prop :=
allRows (fun r =>
  leN (Whole r) (fib (mass r)))
.

Definition BinomialLaw : Prop :=
allRows (fun r => allN (fun j =>
  leN (Slice r j) (binom (TwoMore.subN (mass r) j) j)))
.

Definition SingletonLaw : Prop :=
allN (fun m => allN (fun q =>
  both (eqN (mass (fill m)) m) (eqN (Count (fill m) q) (bound m q))))
.

Definition TagsLaw : Prop :=
allRows (fun r => allN (fun q => allN (fun w =>
  iffP (Taggable r q w) (leN (Count r q) (power w)))))
.

Definition WorstLaw : Prop :=
allN (fun m => allN (fun q => allN (fun w =>
  iffP (allRows (fun r => implies (eqN (mass r) m) (Taggable r q w)))
    (leN (bound m q) (power w)))))
.

Definition PageLaw : Prop :=
allRows (fun r => allN (fun q => allN (fun i =>
  implies (ltN i (Count r q)) (Admits r q (page (Catalog r q) i)))))
.

Definition NumberLaw : Prop :=
allRows (fun r => allN (fun q => allRows (fun e =>
  implies (Admits r q e) (someN (fun i => both (ltN i (Count r q))
    (eqRow (page (Catalog r q) i) e))))))
.

Definition SeparateLaw : Prop :=
allRows (fun r => allN (fun q => allN (fun i => allN (fun j =>
  implies (ltN i (Count r q)) (implies (ltN j (Count r q))
    (implies (eqRow (page (Catalog r q) i) (page (Catalog r q) j)) (eqN i j)))))))
.

Definition TradeLaw : Prop :=
allRows (fun r => allRows (fun e =>
  iffP (valid r e) (both (eqN (width e) (width r))
    (TwoMore.Trade (width r) (chart r) (shifts e)))))
.

Definition WitnessLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allN (fun q => allRows (fun e =>
  implies (TwoMore.Fits n a b) (implies (mem e (Catalog (stock n a b) q))
    (both (TwoMore.Flows n a b (Named n a b e)) (SameTotal n a b q (Named n a b e)))))))))
.

Definition AllLedgersLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allN (fun q => allMap (fun f =>
  implies (TwoMore.Flows n a b f) (implies (SameTotal n a b q f)
    (someRows (fun e => both (mem e (Catalog (stock n a b) q))
      (Matches n f (Named n a b e))))))))))
.

Definition OneNameLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allN (fun q => allRows (fun e => allRows (fun d =>
  implies (mem e (Catalog (stock n a b) q)) (implies (mem d (Catalog (stock n a b) q))
    (implies (Matches n (Named n a b e) (Named n a b d)) (eqRow e d)))))))))
.

Definition RealizeLaw : Prop :=
allRows (fun r =>
  both (TwoMore.Fits (width r) (chart r) (shifts r))
    (eqRow (stock (width r) (chart r) (shifts r)) r))
.



Lemma sum_head a r : mass (a::r)=a+mass r.
Proof. reflexivity. Qed.

Lemma debt a r : Space r<Space (a::r).
Proof. unfold Space,width,addN. rewrite sum_head. cbn [length]. lia. Qed.

Lemma enabled_iff a r q :
    enabled a r q=true <-> 0<a /\ 0<front r /\ q<>1.
Proof.
  unfold enabled. rewrite !andb_true_iff,negb_true_iff,Nat.eqb_neq,!Nat.ltb_lt. tauto.
Qed.

Lemma costs a r q (h:enabled a r q=true) :
    Space ((a-1)::lessHead 1 r)<Space (a::r) /\
    mass (a::r)=mass ((a-1)::lessHead 1 r)+2.
Proof.
  apply enabled_iff in h. destruct r as [|b r];cbn [front hd] in h;[lia|].
  unfold Space,width,addN. cbn [lessHead length]. rewrite !sum_head. lia.
Qed.

Lemma zero_head a r q e : Admits (a::r) q (0::e) <-> Admits r q e.
Proof.
  assert (w:lessHead 0 r=r).
  { destruct r as [|x r];[reflexivity|]. cbn [lessHead]. rewrite Nat.sub_0_r. reflexivity. }
  unfold Admits,both,either,eqN,zero,successor. cbn [valid]. rewrite w,sum_head. intuition lia.
Qed.

Lemma step_head a r q x t :
    Admits (a::r) q (S x::t) <->
      enabled a r q=true /\ Admits ((a-1)::lessHead 1 r) (q-1) (x::t).
Proof.
  rewrite enabled_iff.
  assert (l:front (lessHead 1 r)=front r-1) by (destruct r;reflexivity).
  assert (z:lessHead x (lessHead 1 r)=lessHead (S x) r).
  { destruct r;[reflexivity|]. cbn [lessHead]. f_equal. lia. }
  unfold Admits,both,either,eqN,zero,successor.
  cbn [valid]. rewrite l,z,!sum_head.
  split.
  - intros [[h [k e]] c]. repeat split;try assumption;lia.
  - intros [[h [k lq]] [[u [v e]] c]]. repeat split;try assumption;lia.
Qed.

Lemma clean_map (f:Row -> Row) (inj:forall x y,f x=f y -> x=y)
    (v:Book) (p:NoDup v) : NoDup (map f v).
Proof.
  induction p as [|a w mem fresh ih];[constructor|].
  cbn. constructor;[|exact ih]. intro h.
  apply in_map_iff in h. destruct h as [b [t hb]].
  apply inj in t. subst b. contradiction.
Qed.

Lemma ups e d (h:up e=up d) : e=d.
Proof. destruct e,d;cbn [up] in *;congruence. Qed.

Lemma leaf_ok q : NoDup (leaf q) /\ forall e,In e (leaf q) <-> Admits [] q e.
Proof.
  unfold leaf. destruct (q<=?1) eqn:h;[apply Nat.leb_le in h|apply Nat.leb_gt in h].
  - split;[constructor;[cbn;tauto|constructor]|].
    intros [|x xs];unfold Admits,both,either,eqN,zero,successor,mass;cbn;intuition (try congruence;lia).
  - split;[constructor|].
    intros [|x xs];unfold Admits,both,either,eqN,zero,successor,mass;cbn;intuition (try congruence;lia).
Qed.

Lemma enum_ok h : forall r q,Space r<=h ->
    NoDup (book h r q) /\ forall e,In e (book h r q) <-> Admits r q e.
Proof.
  induction h as [|h ih];intros [|a r] q p;try apply leaf_ok.
  - pose proof (debt a r). lia.
  - pose proof (debt a r). destruct (ih r q (ltac:(lia))) as [fresh left].
    set (nxt:=(a-1)::lessHead 1 r).
    set (rest:=if enabled a r q then map up (book h nxt (q-1)) else []).
    assert (other:forall e, In e rest <->
          enabled a r q=true /\ exists u,Admits nxt (q-1) u /\ up u=e).
    { intro e. unfold rest. destruct (enabled a r q) eqn:ok.
      - assert (k:Space nxt<=h) by (unfold nxt;pose proof (costs _ _ _ ok);lia).
        destruct (ih nxt (q-1) k) as [_ x]. rewrite in_map_iff. split.
        + intros [u [z t]]. split;[reflexivity|]. exists u. split;[apply x|];assumption.
        + intros [_ [u [z t]]]. exists u. split;[|apply x];assumption.
      - cbn. intuition congruence. }
    change (NoDup (map (cons 0) (book h r q)++rest) /\
      forall e,In e (map (cons 0) (book h r q)++rest) <-> Admits (a::r) q e).
    split.
    + apply NoDup_app.
      * apply clean_map;[intros;congruence|exact fresh].
      * unfold rest. destruct (enabled a r q) eqn:test;[|constructor].
        apply clean_map;[exact ups|]. apply ih. unfold nxt. pose proof (costs _ _ _ test). lia.
      * intros e l j. apply in_map_iff in l. destruct l as [x [t _]].
        apply other in j. destruct j as [_ [u [_ v]]]. destruct u;cbn [up] in v;congruence.
    + intro e. rewrite in_app_iff,other,in_map_iff. split.
      * intros [[u [z v]]|[t [u [v z]]]];subst e.
        -- apply zero_head. apply left. exact v.
        -- destruct u as [|x tail];[exact (False_ind _ (proj1 v))|].
           apply step_head. exact (conj t v).
      * intros v. destruct e as [|[|x] tail].
        -- exact (False_ind _ (proj1 v)).
        -- left. exists tail. split;[reflexivity|]. apply left. exact (proj1 (zero_head a r q tail) v).
        -- destruct (proj1 (step_head _ _ _ _ _) v) as [t l]. right. split;[exact t|].
           exists (x::tail). split;[exact l|reflexivity].
Qed.

Theorem listing_law : ListingLaw.
Proof.
  intros r q e. exact (proj2 (enum_ok _ r q (Nat.le_refl _)) e).
Qed.

Theorem distinct_law : DistinctLaw.
Proof.
  intros r q. exact (proj1 (enum_ok _ r q (Nat.le_refl _))).
Qed.

Lemma zero_binom i : binom i 0=1.
Proof. destruct i;reflexivity. Qed.

Lemma initial q : bound 1 q=bound 0 q.
Proof. destruct q as [|[|j]];reflexivity. Qed.

Lemma next_bound m q :
    bound (S (S m)) q=bound (S m) q+(if q=?1 then 0 else bound m (q-1)).
Proof.
  destruct q as [|[|j]].
  - reflexivity.
  - cbn [bound]. rewrite !zero_binom. reflexivity.
  - change (binom (S (S m)-S j) (S j)=binom (S m-S j) (S j)+binom (m-j) j).
    replace (S m-S j) with (m-j) by lia.
    destruct (le_dec j m).
    + replace (S (S m)-S j) with (S (m-j)) by lia. reflexivity.
    + replace (S (S m)-S j) with 0 by lia. replace (m-j) with 0 by lia.
      destruct j;[lia|reflexivity].
Qed.

Lemma mono q x y (h:x<=y) : bound x q<=bound y q.
Proof.
  induction h as [|m h ih];[lia|]. destruct m as [|m].
  - rewrite initial. lia.
  - rewrite next_bound. lia.
Qed.

Lemma fib_pos m : 0<fib m.
Proof. exact (mono 0 0 m (Nat.le_0_l _)). Qed.

Lemma fib_strict x y (h:x<y) (p:1<y) : fib x<fib y.
Proof.
  destruct y as [|[|m]];try lia.
  assert (l:fib x<=fib (S m)) by exact (mono 0 x (S m) (ltac:(lia))).
  pose proof (fib_pos m). change (fib x<fib (S m)+fib m). lia.
Qed.

Lemma leaf_size q : size (leaf q)=bound 0 q.
Proof. destruct q as [|[|j]];reflexivity. Qed.

Lemma branches a h q r :
    size (book (S h) (a::r) q)=size (book h r q)+
    (if enabled a r q then size (book h ((a-1)::lessHead 1 r) (q-1)) else 0).
Proof.
  unfold size. cbn [book]. rewrite length_app,length_map.
  destruct (enabled a r q);[rewrite length_map|];reflexivity.
Qed.

Lemma upper h : forall r q,Space r<=h ->
    size (book h r q) <= bound (mass r) q.
Proof.
  induction h as [|h ih];intros [|a r] q p.
  - exact (Nat.eq_le_incl _ _ (leaf_size q)).
  - pose proof (debt a r). lia.
  - exact (Nat.eq_le_incl _ _ (leaf_size q)).
  - pose proof (debt a r). pose proof (ih r q (ltac:(lia))) as l.
    rewrite branches. destruct (enabled a r q) eqn:test.
    + destruct (costs _ _ _ test) as [w d]. apply enabled_iff in test.
      pose proof (sum_head a r). pose proof (ih ((a-1)::lessHead 1 r) (q-1) (ltac:(lia))).
      pose proof (mono q (mass r) (S (mass ((a-1)::lessHead 1 r))) (ltac:(lia))).
      replace (mass (a::r)) with (S (S (mass ((a-1)::lessHead 1 r)))) by lia.
      rewrite next_bound,(proj2 (Nat.eqb_neq q 1) (ltac:(lia))). lia.
    + rewrite Nat.add_0_r. eapply Nat.le_trans;[exact l|apply mono]. rewrite sum_head. lia.
Qed.

Theorem ceiling_law : CeilingLaw.
Proof. intros r q. exact (upper (Space r) r q (Nat.le_refl _)). Qed.

Lemma full h : forall r q,Space r<=h -> block r -> size (book h r q)=bound (mass r) q.
Proof.
  induction h as [|h ih];intros [|a r] q p b.
  - apply leaf_size.
  - pose proof (debt a r). lia.
  - apply leaf_size.
  - cbn [block] in b. destruct b as [tail z]. pose proof (debt a r).
    rewrite branches,(ih r q (ltac:(lia)) tail),sum_head.
    destruct z as [->|[-> [z|z]]].
    + cbn [enabled]. rewrite Nat.add_0_r. reflexivity.
    + assert (low:front r<=mass r).
      { destruct r as [|c t];[reflexivity|]. rewrite sum_head. change (c<=c+mass t). lia. }
      assert (no:enabled 1 r q=false).
      { destruct (enabled 1 r q) eqn:eq;[apply enabled_iff in eq;lia|reflexivity]. }
      rewrite no,z,Nat.add_0_r. symmetry. apply initial.
    + destruct r as [|c t];[discriminate|]. change (c=1) in z. subst c.
      assert (good:block (0::0::t)).
      { cbn [block] in *. tauto. }
      assert (sz:Space (0::0::t)<=h).
      { unfold Space,width,addN in p |- *. rewrite !sum_head in p |- *. cbn [length] in *. lia. }
      pose proof (ih _ (q-1) sz good) as v.
      rewrite !sum_head in v. cbn [Nat.add] in v.
      rewrite sum_head. change (bound (S (mass t)) q+
        (if enabled 1 (1::t) q then size (book h (0::0::t) (q-1)) else 0)=bound (S (S (mass t))) q).
      rewrite next_bound,v. unfold enabled,front. destruct (q=?1);reflexivity.
Qed.

Theorem achieve_law : AchieveLaw.
Proof. intros r q s. exact (full _ _ _ (Nat.le_refl _) s). Qed.

Lemma tight h : forall r,Space r<=h -> size (book h r 0)=fib (mass r) -> block r.
Proof.
  induction h as [|h ih];intros [|a r] p win.
  - exact I.
  - pose proof (debt a r). lia.
  - exact I.
  - pose proof (debt a r). assert (l:size (book h r 0)<=fib (mass r)) by exact (upper h r 0 (ltac:(lia))).
    pose proof (sum_head a r) as s. rewrite branches in win. cbn [block].
    destruct (enabled a r 0) eqn:yes.
    + destruct (costs _ _ _ yes) as [w d]. apply enabled_iff in yes.
      destruct yes as [pos [k _]]. set (u:=(a-1)::lessHead 1 r) in *.
      assert (p2:size (book h u (0-1))<=fib (mass u)) by exact (upper h u 0 (ltac:(lia))).
      assert (step:fib (mass (a::r))=fib (S (mass u))+fib (mass u)).
      { replace (mass (a::r)) with (S (S (mass u))) by lia. reflexivity. }
      assert (m:fib (mass r)<=fib (S (mass u))) by exact (mono 0 (mass r) (S (mass u)) (ltac:(lia))).
      assert (ex:mass r=S (mass u)).
      { assert (low:front r<=mass r).
        { destruct r as [|c t];[reflexivity|]. rewrite sum_head. change (c<=c+mass t). lia. }
        destruct (lt_dec (mass r) (S (mass u)));[|lia].
        pose proof (fib_strict (mass r) (S (mass u)) (ltac:(lia)) (ltac:(lia))). lia. }
      specialize (ih r (ltac:(lia)) (ltac:(lia))). split;[exact ih|]. right. split;[lia|]. right.
      destruct r as [|b bs];cbn [front hd block] in *;intuition lia.
    + rewrite Nat.add_0_r in win.
      assert (z:fib (mass r)<=fib (mass (a::r))) by exact (mono 0 (mass r) (mass (a::r)) (ltac:(lia))).
      split;[apply ih;lia|]. destruct (lt_dec 1 (mass (a::r))) as [l1|l1];[|lia].
      destruct (Nat.eq_dec a 0) as [->|ne];[tauto|].
      pose proof (fib_strict (mass r) (mass (a::r)) (ltac:(lia)) l1). lia.
Qed.

Theorem equality_law : EqualityLaw.
Proof.
  intro r. split;[apply (tight (Space r) r (Nat.le_refl _))|exact (achieve_law r 0)].
Qed.

Theorem fibonacci_law : FibonacciLaw.
Proof. intro r. exact (ceiling_law r 0). Qed.

Theorem binomial_law : BinomialLaw.
Proof. intros r j. exact (ceiling_law r (S j)). Qed.

Lemma fill_good m : mass (fill m)=m /\ block (fill m).
Proof.
  induction m as [|m [p t]];[split;[reflexivity|exact I]|].
  change (mass (1::fill m)=S m /\ block (1::fill m)).
  rewrite sum_head,p. split;[lia|].
  split;[exact t|]. right. split;[reflexivity|].
  destruct m;[left|right];reflexivity.
Qed.

Theorem singleton_law : SingletonLaw.
Proof.
  intros m q. destruct (fill_good m) as [w b].
  pose proof (achieve_law _ q b) as l. rewrite w in l. exact (conj w l).
Qed.

Theorem tags_law : TagsLaw.
Proof. intros r q w. exact (RunNames.bits_law _ _). Qed.

Theorem worst_law : WorstLaw.
Proof.
  intros m q w. split.
  - intro h. destruct (singleton_law m q) as [p c].
    pose proof (proj1 (tags_law _ _ _) (h (fill m) p)) as t.
    unfold eqN in c. rewrite <- c. exact t.
  - intros h r e. unfold eqN in e. apply (proj2 (tags_law _ _ _)).
    apply (Nat.le_trans _ _ _ (ceiling_law r q)). rewrite e. exact h.
Qed.

Theorem page_law : PageLaw.
Proof.
  intros r q i p. apply (proj1 (listing_law _ _ _)). apply nth_In. exact p.
Qed.

Theorem number_law : NumberLaw.
Proof.
  intros r q e h. apply (proj2 (listing_law _ _ _)) in h.
  destruct (In_nth _ _ [] h) as [i [l p]]. exists i. exact (conj l p).
Qed.

Theorem separate_law : SeparateLaw.
Proof.
  intros r q i j l u e.
  exact (proj1 (NoDup_nth (Catalog r q) []) (distinct_law r q) i j l u e).
Qed.

Lemma less_same r : lessHead 0 r=r.
Proof. destruct r;[reflexivity|]. cbn [lessHead]. rewrite Nat.sub_0_r. reflexivity. Qed.

Lemma chain r : forall e c,
    c<=front r /\ valid (lessHead c r) e <->
    length e=length r /\ forall i,i<=length r -> carry c e i + atBin e i <= atBin r i.
Proof.
  induction r as [|a r ih];intros [|x t] c.
  - cbn [front hd lessHead valid length]. split.
    + intros [l _]. split;[reflexivity|]. intros i hi. assert (i=0) by lia.
      subst i. change (c+0<=0). lia.
    + intros [_ p]. specialize (p 0 (Nat.le_refl _)). change (c+0<=0) in p. tauto || lia.
  - cbn [front lessHead valid length]. intuition lia.
  - cbn [front lessHead valid length]. intuition lia.
  - cbn [valid lessHead]. change (front (a::r)) with a.
    rewrite (ih t x). cbn [length].
    assert (next:forall i,carry c (x::t) (S i)=carry x t i) by (intros [|i];reflexivity).
    split.
    + intros [l [h [len u]]]. split;[lia|]. intros [|i] hi.
      * change (c+x<=a). lia.
      * rewrite next. apply u. lia.
    + intros [len u]. assert (t0:c+x<=a) by exact (u 0 (Nat.le_0_l _)).
      repeat split;try lia. intros i hi. specialize (u (S i) (ltac:(lia))).
      rewrite next in u. exact u.
Qed.

Theorem trade_law : TradeLaw.
Proof.
  intros r e. pose proof (chain r e 0) as c. rewrite less_same in c.
  assert (first:forall i,shifts e i=carry 0 e i) by (intros [|i];reflexivity).
  split.
  - intro h. destruct (proj1 c (conj (Nat.le_0_l _) h)) as [l t].
    split;[exact l|]. split;[reflexivity|]. intros i hi.
    specialize (t i hi). rewrite <- first in t. exact t.
  - intros [l [_ q]].
    assert (t:forall i,i<=length r -> carry 0 e i+atBin e i<=atBin r i).
    { intros i hi. rewrite <- first. exact (q i hi). }
    exact (proj2 (proj2 c (conj l t))).
Qed.

Lemma grid_len n v : width (map v (seq 0 n))=n.
Proof. unfold width. rewrite length_map,length_seq. reflexivity. Qed.

Lemma grid_at n i (v:View) (l:i<n) : atBin (map v (seq 0 n)) i=v i.
Proof.
  unfold atBin. rewrite (nth_indep _ _ (v 0)) by (rewrite length_map,length_seq;exact l).
  rewrite map_nth,seq_nth by exact l. reflexivity.
Qed.

Lemma past r i (h:width r<=i) : atBin r i=0.
Proof. unfold atBin. apply nth_overflow. exact h. Qed.

Lemma row_eq e d (p:width e=width d) (h:forall i,i<width e -> atBin e i=atBin d i) : e=d.
Proof. exact (nth_ext _ _ 0 0 p h). Qed.

Lemma same_sum n f g (h:forall i,i<=n -> f i=g i) :
    TwoMore.Amount n f=TwoMore.Amount n g.
Proof.
  induction n as [|n ih].
  - change (f 0=g 0). apply h. lia.
  - change (TwoMore.Amount n f+f (S n)=TwoMore.Amount n g+g (S n)).
    rewrite ih,h;try reflexivity;try lia. intros;apply h;lia.
Qed.

Lemma shift_sum n e (w:width e=n) : TwoMore.Amount n (shifts e)=mass e.
Proof.
  assert (h:map (atBin e) (seq 0 n)=e).
  { apply row_eq;[rewrite grid_len;lia|]. intro i. rewrite grid_len. apply grid_at. }
  assert (main:forall i,TwoMore.Amount i (shifts e)=mass (map (atBin e) (seq 0 i))).
  { intro i. induction i as [|i ih];[reflexivity|].
    change (TwoMore.Amount i (shifts e)+atBin e i=mass (map (atBin e) (seq 0 (S i)))).
    rewrite ih.
    rewrite seq_S,map_app. unfold mass. rewrite list_sum_app. cbn [map list_sum fold_right]. rewrite Nat.add_0_r. reflexivity. }
  rewrite main,h. reflexivity.
Qed.

Lemma amount_named n a b e (w:width e=n) :
    TwoMore.Amount n (Named n a b e)=TwoMore.Low n a b+mass e.
Proof.
  assert (h:forall i, TwoMore.Amount i (Named n a b e)=
      TwoMore.Amount i (TwoMore.Base n a b)+TwoMore.Amount i (shifts e)).
  { intro i. induction i as [|i ih];[reflexivity|].
    rewrite !TwoMore.amount_step,ih.
    unfold Named,TwoMore.Lift,addN. lia. }
  rewrite h,(shift_sum _ _ w). reflexivity.
Qed.

Lemma empty_end n a b (p:TwoMore.Fits n a b) : TwoMore.Room n a b n=0.
Proof.
  pose proof (proj1 (proj2 (proj1 (TwoMore.baseline_law _ _ _) p)) n (Nat.le_refl _)) as l.
  unfold eqN,addN in l. rewrite TwoMore.pad_end in l. lia.
Qed.

Lemma source_at n a b (p:TwoMore.Fits n a b) i (l:i<=n) :
    chart (stock n a b) i=TwoMore.Room n a b i.
Proof.
  unfold chart,stock. destruct (Nat.eq_dec i n) as [->|ne].
  - rewrite (empty_end _ _ _ p). apply past. rewrite grid_len. lia.
  - apply grid_at. lia.
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  intros n a b q e fit m. destruct (proj1 (listing_law _ _ _) m) as [v h].
  destruct (proj1 (trade_law _ _) v) as [w p].
  assert (len:width (stock n a b)=n) by apply grid_len.
  assert (short:width e=n) by exact (eq_trans w len). rewrite len in p.
  split.
  - apply (proj2 (TwoMore.lift_law _ _ _ _)). split;[exact fit|].
    split;[reflexivity|]. intros i hi. rewrite <- (source_at _ _ _ fit i hi). exact (proj2 p i hi).
  - destruct h as [z|x];[left;exact z|].
    right. exists (mass e). split;[exact x|exact (amount_named _ _ _ _ short)].
Qed.

Lemma convert n a b f (h:TwoMore.Flows n a b f) :
    exists e,valid (stock n a b) e /\ Matches n f (Named n a b e).
Proof.
  assert (fit:TwoMore.Fits n a b).
  { apply (proj1 (TwoMore.reports_law _ _ _)). exists f. exact h. }
  destruct (TwoMore.all_law _ _ _ _ h) as [t w].
  set (z:=TwoMore.Extra n a b f).
  set (e:=extract n z).
  assert (len:width (stock n a b)=n) by apply grid_len.
  assert (we:width e=n) by apply grid_len.
  assert (aligned:forall i,i<=S n -> shifts e i=z i).
  { intros [|i] hi;[symmetry;exact (proj1 t)|].
    change (atBin e i=z (S i)). destruct (lt_dec i n) as [l|ne].
    - exact (grid_at n i (fun j=>z (S j)) l).
    - assert (i=n) by lia. subst i.
      assert (p:z n+z (S n)<=TwoMore.Room n a b n) by exact (proj2 t n (Nat.le_refl _)).
      rewrite (empty_end _ _ _ fit) in p.
      rewrite (past e n (ltac:(lia))). lia. }
  exists e. split.
  - apply (proj2 (trade_law _ _)). rewrite len. split;[exact we|].
    split;[reflexivity|]. intros i hi. unfold leN in hi.
    change (shifts e i+shifts e (S i)<=chart (stock n a b) i).
    rewrite (source_at _ _ _ fit i hi),!aligned by lia. exact (proj2 t i hi).
  - intros i hi. unfold leN in hi. change (f i=TwoMore.Base n a b i+shifts e i).
    rewrite aligned by lia. exact (w i hi).
Qed.

Theorem all_ledgers_law : AllLedgersLaw.
Proof.
  intros n a b q f h t. destruct (convert _ _ _ _ h) as [e [v w]].
  assert (len:width e=n).
  { pose proof (proj1 (proj1 (trade_law _ _) v)) as y. unfold eqN,stock in y. rewrite grid_len in y. exact y. }
  exists e. split;[apply (proj2 (listing_law _ _ _))|exact w]. split;[exact v|].
  pose proof (same_sum n f (Named n a b e) w) as eq. rewrite (amount_named _ _ _ _ len) in eq.
  destruct t as [z|[j [u r]]];[left;exact z|]. right.
  unfold eqN,successor in u |- *. unfold eqN,addN in r. lia.
Qed.

Theorem one_name_law : OneNameLaw.
Proof.
  intros n a b q e d h k p.
  pose proof (proj1 (proj1 (trade_law _ _) (proj1 (proj1 (listing_law _ _ _) h)))) as u.
  pose proof (proj1 (proj1 (trade_law _ _) (proj1 (proj1 (listing_law _ _ _) k)))) as v.
  unfold eqN,stock in u,v. rewrite grid_len in u,v.
  apply row_eq;[lia|]. intros i hi. rewrite u in hi. specialize (p (S i) hi).
  change (TwoMore.Base n a b (S i)+atBin e i=TwoMore.Base n a b (S i)+atBin d i) in p. lia.
Qed.

Theorem realize_law : RealizeLaw.
Proof.
  intro r. set (a:=chart r). set (b:=shifts r). set (n:=width r).
  set (z:=fun _:nat=>0).
  assert (endA:a n=0) by exact (past r n (Nat.le_refl _)).
  assert (rows:TwoMore.Ledger n a b z a z).
  { split;[reflexivity|]. split.
    - intros i hi. unfold TwoMore.Pad,eqN,sameN,choose,addN,zero,z.
      destruct (i=?n) eqn:c.
      + apply Nat.eqb_eq in c. subst i. lia.
      + lia.
    - split;[reflexivity|]. split;[|exact endA].
      intros i hi. change (a i=0+a i+0). lia. }
  assert (h:TwoMore.Flows n a b z) by (exists z,a;exact rows).
  assert (f:TwoMore.Fits n a b).
  { apply (proj1 (TwoMore.reports_law _ _ _)). exists z. exact h. }
  assert (l:forall i,i<=n -> TwoMore.Base n a b i=0).
  { intros i hi. pose proof (proj2 (TwoMore.all_law n a b z h) i hi) as w.
    unfold eqN,TwoMore.Lift,addN,z in w. lia. }
  split;[exact f|]. apply row_eq;[apply grid_len|].
  intros i hi. unfold stock in hi. rewrite grid_len in hi.
  change (chart (stock n a b) i=a i). rewrite (source_at _ _ _ f i (ltac:(lia))).
  assert (e:a i=TwoMore.Singles n a b z i).
  { exact (proj2 (TwoMore.recover_law _ _ _ _ _ _ i rows (Nat.lt_le_incl _ _ hi))). }
  unfold TwoMore.Room,TwoMore.Singles,addN,successor.
  rewrite (l i (Nat.lt_le_incl _ _ hi)),(l (S i) hi). symmetry. exact e.
Qed.

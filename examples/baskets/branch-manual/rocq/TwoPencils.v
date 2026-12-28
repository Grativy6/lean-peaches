From Stdlib Require Import Arith Lia Bool List.
Import ListNotations.
Require Import RunNames LineItems.

Definition Row := list nat.
Definition Book := list Row.
Definition allRows (p:Row -> Prop) := forall r,p r.
Definition member (v:Book) (r:Row) := In r v.
Definition unique (v:Book) := NoDup v.
Definition size (v:Book) := length v.
Definition mass (r:Row) := list_sum r.
Fixpoint oddCount (l:Row) : nat :=
  match l with []=>0 | x::r=> x mod 2+oddCount r end.
Fixpoint stamp (l:Row) : nat :=
  match l with []=>0 | x::r=> (if x mod 2 =? 1 then x else 0)+stamp r end.
Fixpoint legal (order:bool) (d:nat) (l:Row) : bool :=
  match l with []=>true | x::r => (d<=?x) && legal order (if order then x else d) r end.
Definition raise (d:nat) (l:Row) : Row :=
  match l with []=>[] | x::r => (d+x)::r end.
Fixpoint words (m:nat) : Book :=
  match m with 0=>[[]] | S n => map (cons 1) (words n) ++
    (if n=?0 then [] else map (raise 1) (words n)) end.
Definition selectRows (v:Book) (test:Row -> bool) := filter test v.
Fixpoint fib (m:nat) :=
  match m with 0=>0 | S n=> match n with 0=>1 | S i => fib n + fib i end end.
Fixpoint addUp (f:View) (n:nat) :=
  match n with 0=>0 | S i=>addUp f i+f i end.
Definition under (i j:nat) := i<?j.
Definition minus (i j:nat) := i-j.
Definition times (i j:nat) := i*j.
Fixpoint insertAt (v:nat) (l:Row) :=
  match l with []=>[v] | x::r=> if x<?v then x::insertAt v r else v::x::r end.
Definition doubleAll (r:Row) := map (fun x => 2*x) r.
Fixpoint evenHalf (l:Row) :=
  match l with []=>[] | x::r=> if x mod 2 =? 1 then evenHalf r else x/2 :: evenHalf r end.
Definition equalRow (r t:Row) := r=t.
Definition residue (i j:nat) := i mod j.
Definition Counted (p:Row -> Prop) (n:nat) :=
  exists v:Book, NoDup v /\ length v=n /\ forall r,In r v <-> p r.
Definition Lead (x:nat) (r:Row) := match r with []=>False | y::_=>x<=y end.
Definition bad (k:nat) (r:Row) := mass r=S (2*k) /\ legal false 2 r=true /\ oddCount r=1.
Fixpoint copies (v:nat) (s:Row) :=
  match s with []=>0 | x::r=>(if x=?v then 1 else 0)+copies v r end.
Fixpoint sorted (s:Row) :=
  match s with []=>[] | x::r=>insertAt x (sorted r) end.
Definition Grid := nat -> View.
Definition allGrids (p:Grid -> Prop) := forall f,p f.

Definition Forms : bool -> nat -> nat -> Book :=
fun o d m => selectRows (words m) (legal o d)
.

Definition Part : nat -> nat :=
fun m => size (Forms lit one m)
.

Definition Raw : bool -> nat -> nat :=
fun o m => size (Forms o two m)
.

Definition Room : nat -> nat :=
fun k => successor (times two k)
.

Definition AnyRow : bool -> nat -> Row -> Prop :=
fun o m r => both (eqN (mass r) m) (eqB (legal o two r) lit)
.

Definition Eligible : bool -> nat -> Row -> Prop :=
fun o k r => both (AnyRow o (Room k) r) (leN three (oddCount r))
.

Definition Wins : bool -> nat -> Book :=
fun o k => selectRows (Forms o two (Room k)) (fun r => under two (oddCount r))
.

Definition Lone : bool -> nat -> Book :=
fun o k => selectRows (Forms o two (Room k)) (fun r => sameN (oddCount r) one)
.

Definition Rejected : bool -> nat -> nat :=
fun o k => size (Lone o k)
.

Definition Manuals : nat -> nat :=
fun k => size (Wins lit k)
.

Definition Layouts : nat -> nat :=
fun k => size (Wins off k)
.

Definition Suffix : nat -> nat :=
fun k => addUp Part k
.

Definition Shapes : nat -> nat :=
fun k => minus (minus (Part (Room k)) (Part (times two k))) (Suffix k)
.

Definition Orders : nat -> nat :=
fun k => minus (fib (times two k)) (times (successor k) (power (minus k two)))
.

Definition Hole : nat -> nat -> Row -> Prop :=
fun k j r => both (member (Lone lit k) r)
    (eqN (stamp r) (Room (minus k j)))
.

Definition Make : nat -> nat -> Row -> Row :=
fun k j r => insertAt (Room (minus k j)) (doubleAll r)
.

Definition Reorder : Row -> Row -> Prop :=
fun r t => allN (fun i => eqN (copies i r) (copies i t))
.

Definition Column : nat -> nat -> nat :=
fun m d => size (Forms lit d m)
.

Definition Cell : Grid -> nat -> nat -> Prop :=
fun g m d => both (implies (eqN m zero) (eqN (g m d) one))
  (implies (ltN zero m) (both (implies (ltN m d) (eqN (g m d) zero))
    (implies (leN d m) (eqN (g m d) (addN (g m (successor d)) (g (minus m d) d))))))
.

Definition Table : nat -> Grid -> Prop :=
fun n g => allN (fun m => allN (fun d => implies (leN m n)
  (implies (ltN zero d) (implies (leN d (successor n)) (Cell g m d)))))
.

Definition ReadCount : nat -> Grid -> nat :=
fun k g => minus (minus (g (Room k) one) (g (times two k) one))
  (addUp (fun j => g j one) k)
.

Definition WordLaw : Prop :=
allN (fun m => allRows (fun r =>
  iffP (member (words m) r)
    (both (eqN (mass r) m) (eqB (legal off one r) lit))))
.

Definition DistinctLaw : Prop :=
allN (fun m =>
  unique (words m))
.

Definition DividerLaw : Prop :=
allN (fun m =>
  eqN (size (words (successor m))) (power m))
.

Definition ListLaw : Prop :=
allB (fun o => allN (fun k => allRows (fun r =>
  iffP (member (Wins o k) r) (Eligible o k r))))
.

Definition OnceLaw : Prop :=
allB (fun o => allN (fun k =>
  unique (Wins o k)))
.

Definition ParityLaw : Prop :=
allRows (fun r =>
  eqN (residue (oddCount r) two) (residue (mass r) two))
.

Definition SplitLaw : Prop :=
allB (fun o => allN (fun k =>
  eqN (Raw o (Room k)) (addN (size (Wins o k)) (Rejected o k))))
.

Definition UnitLaw : Prop :=
allN (fun m =>
  eqN (Part (successor m)) (addN (Part m) (Raw lit (successor m))))
.

Definition PathLaw : Prop :=
allN (fun m =>
  eqN (Raw off (successor m)) (fib m))
.

Definition OddStepLaw : Prop :=
allN (fun k =>
  eqN (Rejected off (successor k))
    (addN (times two (Rejected off k)) (size (words k))))
.

Definition MarkedLaw : Prop :=
allN (fun k =>
  implies (leN two k) (eqN (Rejected off k)
    (times (successor k) (power (minus k two)))))
.

Definition InsertLaw : Prop :=
allN (fun k => allN (fun j => allRows (fun r =>
  implies (ltN j k) (implies (member (Forms lit one j) r)
    (both (Hole k j (Make k j r)) (equalRow (evenHalf (Make k j r)) r))))))
.

Definition RemoveLaw : Prop :=
allN (fun k => allN (fun j => allRows (fun r =>
  implies (ltN j k) (implies (Hole k j r)
    (both (member (Forms lit one j) (evenHalf r)) (equalRow (Make k j (evenHalf r)) r))))))
.

Definition OddSumLaw : Prop :=
allN (fun k =>
  eqN (Rejected lit k) (Suffix k))
.

Definition FamilyLaw : Prop :=
allN (fun k =>
  eqN (Manuals k) (Shapes k))
.

Definition OrderLaw : Prop :=
allN (fun k =>
  implies (leN two k) (eqN (Layouts k) (Orders k)))
.

Definition TagLaw : Prop :=
allN (fun k => allN (fun b =>
  iffP (CanLabel (Manuals k) (power b)) (leN (Shapes k) (power b))))
.

Definition CanonicalLaw : Prop :=
allN (fun k => allRows (fun r =>
  implies (member (Wins off k) r)
    (both (member (Wins lit k) (sorted r)) (Reorder r (sorted r)))))
.

Definition RigidLaw : Prop :=
allN (fun k => allRows (fun r => allRows (fun t =>
  implies (member (Wins lit k) r) (implies (member (Wins lit k) t)
    (implies (Reorder r t) (equalRow r t))))))
.

Definition QuotientLaw : Prop :=
allN (fun k => allRows (fun r => allRows (fun t =>
  implies (member (Wins off k) r) (implies (member (Wins off k) t)
    (iffP (equalRow (sorted r) (sorted t)) (Reorder r t))))))
.

Definition ReturnLaw : Prop :=
allN (fun k => allRows (fun r =>
  implies (member (Wins lit k) r)
    (both (member (Wins off k) r) (equalRow (sorted r) r))))
.

Definition CoinLaw : Prop :=
allN (fun m => allN (fun d =>
  implies (ltN zero d) (implies (leN d m)
    (eqN (Column m d) (addN (Column m (successor d)) (Column (minus m d) d))))))
.

Definition TableLaw : Prop :=
allN (fun n =>
  Table n Column)
.

Definition CellLaw : Prop :=
allN (fun n => allGrids (fun g => allN (fun m => allN (fun d =>
  implies (Table n g) (implies (leN m n) (implies (ltN zero d)
      (implies (leN d (successor n)) (eqN (g m d) (Column m d)))))))))
.

Definition ReadLaw : Prop :=
allN (fun k => allGrids (fun g =>
  implies (Table (Room k) g) (eqN (Manuals k) (ReadCount k g))))
.



Lemma mass_step x r : mass (x::r)=x+mass r.
Proof. reflexivity. Qed.

Lemma legal_step o d x r :
    legal o d (x::r)=true <-> d<=x /\ legal o (if o then x else d) r=true.
Proof. cbn [legal]. rewrite andb_true_iff,Nat.leb_le. reflexivity. Qed.

Lemma good_down o r : forall d,legal o d r=true -> 1<=d -> legal false 1 r=true.
Proof.
  induction r as [|x t ih];intros d h p;[reflexivity|].
  apply legal_step in h. apply legal_step. split;[lia|].
  apply (ih _ (proj2 h)). destruct o;lia.
Qed.

Lemma nonempty_row m r (p:mass r=m) (h:0<m) : exists x t,r=x::t.
Proof. destruct r as [|x t];[change (0=m) in p;lia|exists x,t;reflexivity]. Qed.

Lemma map_ok (f:Row->Row) (inj:forall a b,f a=f b -> a=b)
    (v:Book) (p:NoDup v) : NoDup (map f v).
Proof.
  induction p as [|a w absent fresh ih];[constructor|].
  cbn. constructor;[|exact ih]. intro h.
  apply in_map_iff in h. destruct h as [b [t hb]]. apply inj in t. subst b. contradiction.
Qed.

Lemma word_step n : words (S n)=map (cons 1) (words n) ++
      (if n=?0 then [] else map (raise 1) (words n)).
Proof. reflexivity. Qed.

Theorem word_law : WordLaw.
Proof.
  intros n r. unfold iffP,member,both,eqN,eqB,one,off,lit. revert r.
  induction n as [|n ih];intro r.
  - destruct r as [|x t].
    + cbn. tauto.
    + rewrite legal_step,mass_step. cbn [words In]. intuition (try discriminate;lia).
  - rewrite word_step,in_app_iff,in_map_iff. split.
    + intros [[u [<- h]]|h].
      * destruct (proj1 (ih _) h) as [v p]. rewrite mass_step,legal_step.
        split;[lia|split;[lia|exact p]].
      * destruct (n=?0) eqn:l;[contradiction|]. apply Nat.eqb_neq in l.
        apply in_map_iff in h. destruct h as [u [<- h]].
        destruct (proj1 (ih _) h) as [e p].
        destruct (nonempty_row _ _ e (ltac:(lia))) as [x [t ->]].
        rewrite mass_step in e. apply legal_step in p.
        cbn [raise]. rewrite mass_step,legal_step. split;[lia|split;[lia|exact (proj2 p)]].
    + intros [e p]. destruct (nonempty_row _ _ e (ltac:(lia))) as [x [t ->]].
      rewrite mass_step in e. apply legal_step in p. destruct (Nat.eq_dec x 1) as [->|l].
      * left. exists t. split;[reflexivity|]. apply ih. split;[lia|exact (proj2 p)].
      * right. rewrite (proj2 (Nat.eqb_neq n 0) (ltac:(lia))),in_map_iff.
        exists (x-1::t). split;[cbn [raise];f_equal;lia|]. apply ih.
        rewrite mass_step,legal_step. split;[lia|split;[lia|exact (proj2 p)]].
Qed.

Theorem distinct_law : DistinctLaw.
Proof.
  intro n. unfold unique. induction n as [|n ih].
  - cbn [words]. constructor;[cbn;tauto|constructor].
  - rewrite word_step. apply NoDup_app.
    + apply map_ok;[intros;congruence|exact ih].
    + destruct (n=?0);[constructor|]. apply map_ok;[|exact ih].
      intros [|x xs] [|y ys] e;cbn [raise] in e;try congruence.
      injection e as a b. f_equal;[lia|exact b].
    + intros a x y. apply in_map_iff in x. destruct x as [u [<- _]].
      destruct (n=?0);[contradiction|]. apply in_map_iff in y.
      destruct y as [v [eq h]].
      assert (e:legal false 1 v=true) by exact (proj2 (proj1 (word_law _ _) h)).
      destruct v as [|i v];[discriminate|]. apply legal_step in e.
      cbn [raise] in eq. injection eq as l _. lia.
Qed.

Theorem divider_law : DividerLaw.
Proof.
  intro m. change (length (words (S m))=2^m).
  induction m as [|m ih];[reflexivity|]. rewrite (word_step (S m)).
  rewrite length_app. change ((S m=?0)) with false. cbv beta iota. rewrite !length_map. change (length (words (S m))+length (words (S m))=2^S m). rewrite ih,Nat.pow_succ_r by lia. lia.
Qed.

Lemma card_unique p a b (u:Counted p a) (v:Counted p b) : a=b.
Proof.
  destruct u as [s [x [<- h]]]. destruct v as [t [y [<- g]]].
  apply Nat.le_antisymm.
  - apply NoDup_incl_length;[exact x|]. intros i l. apply g. apply h. exact l.
  - apply NoDup_incl_length;[exact y|]. intros i l. apply h. apply g. exact l.
Qed.

Lemma card_map (p q:Row->Prop) m (f:Row->Row) (h:Counted p m)
    (push:forall r,p r -> q (f r)) (inj:forall r s,p r -> p s -> f r=f s -> r=s)
    (pull:forall r,q r -> exists s,p s /\ f s=r) : Counted q m.
Proof.
  destruct h as [v [d [<- ok]]].
  assert (nodup:forall xs:Book,NoDup xs -> (forall r,In r xs -> p r) -> NoDup (map f xs)).
  { intros xs a. induction a as [|r t sep head ih];intro k;[constructor|].
    assert (rest:forall w,In w t -> p w) by (intros;apply k;right;assumption).
    cbn. constructor;[|exact (ih rest)]. intro b. apply in_map_iff in b.
    destruct b as [s [e hs]]. apply sep. rewrite <- (inj s r (rest _ hs) (k r (or_introl eq_refl)) e).
    exact hs. }
  exists (map f v). split;[apply nodup;[assumption|intros i w;apply ok;assumption]|].
  split;[apply length_map|]. intro r. rewrite in_map_iff. split.
  - intros [s [<- l]]. apply push. apply ok. exact l.
  - intro h. destruct (pull _ h) as [s [k t]]. exists s. split;[exact t|apply ok;exact k].
Qed.

Lemma card_plus (p q t:Row->Prop) a b
    (left:Counted p a) (right:Counted q b) (sep:forall r,p r -> q r -> False)
    (bothWays:forall r,t r <-> p r \/ q r) : Counted t (a+b).
Proof.
  destruct left as [v [d [<- h]]]. destruct right as [w [e [<- g]]].
  exists (v++w). split.
  - apply NoDup_app;[exact d|exact e|]. intros i hi hj. exact (sep i (proj1 (h _) hi) (proj1 (g _) hj)).
  - split;[apply length_app|]. intro i. rewrite in_app_iff,h,g,bothWays. tauto.
Qed.

Lemma to_forms o d n r (l:1<=d) :
    In r (Forms o d n) <-> mass r=n /\ legal o d r=true.
Proof.
  unfold Forms,selectRows. rewrite filter_In. split.
  - intros [w h]. exact (conj (proj1 (proj1 (word_law _ _) w)) h).
  - intros [e h]. split;[|exact h]. apply (proj2 (word_law _ _)).
    exact (conj e (good_down o r d h l)).
Qed.

Lemma form_distinct o d n : NoDup (Forms o d n).
Proof. apply NoDup_filter. exact (distinct_law n). Qed.

Lemma valid_count o n : Counted (AnyRow o n) (Raw o n).
Proof.
  exists (Forms o 2 n). split;[apply form_distinct|]. split;[reflexivity|].
  intro r. exact (to_forms o 2 n r (ltac:(lia))).
Qed.

Lemma partition_count n :
    Counted (fun r => mass r=n /\ legal true 1 r=true) (Part n).
Proof.
  exists (Forms true 1 n). split;[apply form_distinct|]. split;[reflexivity|].
  intro r. apply to_forms. lia.
Qed.

Theorem list_law : ListLaw.
Proof.
  intros o k r. unfold iffP,member,Wins,selectRows,Eligible,both,AnyRow,eqN,leN,eqB,under,lit,two,three.
  rewrite filter_In,(to_forms o 2 _ _ (ltac:(lia))),Nat.ltb_lt. reflexivity.
Qed.

Theorem once_law : OnceLaw.
Proof. intros o k. apply NoDup_filter. apply form_distinct. Qed.

Lemma halves x : x=x/2+x/2+x mod 2 /\ x mod 2<2.
Proof.
  pose proof (Nat.div_mod x 2 (ltac:(lia))). pose proof (Nat.mod_upper_bound x 2 (ltac:(lia))). lia.
Qed.

Theorem parity_law : ParityLaw.
Proof.
  intro r. unfold eqN,residue,two. induction r as [|x t ih];[reflexivity|].
  cbn [oddCount]. rewrite mass_step.
  pose proof (halves x). pose proof (halves (mass t)). pose proof (halves (oddCount t)).
  pose proof (halves (x mod 2+oddCount t)). pose proof (halves (x+mass t)). lia.
Qed.

Lemma to_lone o k r : In r (Lone o k) <-> AnyRow o (Room k) r /\ oddCount r=1.
Proof.
  unfold Lone,selectRows,AnyRow,both,eqN,eqB,lit,two,sameN,one.
  rewrite filter_In,(to_forms o 2 _ _ (ltac:(lia))),Nat.eqb_eq. reflexivity.
Qed.

Lemma lone_count o k :
    Counted (fun r=>AnyRow o (Room k) r /\ oddCount r=1) (Rejected o k).
Proof.
  exists (Lone o k). split;[apply NoDup_filter;apply form_distinct|].
  split;[reflexivity|intro r;apply to_lone].
Qed.

Theorem split_law : SplitLaw.
Proof.
  intros o k. assert (win:Counted (Eligible o k) (size (Wins o k))).
  { exists (Wins o k). split;[exact (once_law _ _)|]. split;[reflexivity|intro r;exact (list_law _ _ _)]. }
  refine (card_unique _ _ _ (valid_count o (Room k)) _).
  refine (card_plus _ _ _ _ _ win (lone_count o k) _ _).
  - intros r [_ q] [_ e]. change (3<=oddCount r) in q. lia.
  - intro r. pose proof (parity_law r) as h. unfold eqN,residue,two in h.
    unfold Eligible,both,leN,three. split.
    + intro e. assert (a:mass r=S (2*k)) by exact (proj1 e).
      pose proof (halves (oddCount r)). pose proof (halves (mass r)).
      destruct (le_dec 3 (oddCount r));[left|right];split;try assumption;lia.
    + tauto.
Qed.

Theorem unit_law : UnitLaw.
Proof.
  intro m.
  set (headUnit:=fun r:Row=>exists t:Row,mass t=m /\ legal true 1 t=true /\ r=1::t).
  assert (w:Counted headUnit (Part m)).
  { refine (card_map _ _ _ (cons 1) (partition_count m) _ _ _).
    - intros t [p h]. exists t. tauto.
    - intros r s _ _ e. congruence.
    - intros r [t [p [h ->]]]. exists t. tauto. }
  refine (card_unique _ _ _ (partition_count (S m)) _).
  refine (card_plus _ _ _ _ _ w (valid_count true (S m)) _ _).
  - intros r [t [_ [_ ->]]] [_ v]. change (legal true 2 (1::t)=true) in v. apply legal_step in v. lia.
  - intro r.
    change (mass r=S m /\ legal true 1 r=true <-> headUnit r \/ mass r=S m /\ legal true 2 r=true).
    split.
    + intros [e h]. destruct (nonempty_row _ _ e (ltac:(lia))) as [x [t ->]].
      apply legal_step in h. destruct (Nat.eq_dec x 1) as [->|u].
      * left. exists t. rewrite mass_step in e. change (1<=1 /\ legal true 1 t=true) in h. intuition lia.
      * right. split;[exact e|apply legal_step;split;[lia|exact (proj2 h)]].
    + intros [[t [e [h ->]]]|[e h]].
      * rewrite mass_step,legal_step. split;[lia|split;[lia|exact h]].
      * destruct (nonempty_row _ _ e (ltac:(lia))) as [x [t ->]]. apply legal_step in h.
        split;[exact e|apply legal_step;split;[lia|exact (proj2 h)]].
Qed.

Lemma path_step m : Raw false (m+3)=Raw false (m+2)+Raw false (m+1).
Proof.
  set (big:=fun r:Row=>exists x t,r=x::t /\ 3<=x /\ mass r=m+3 /\ legal false 2 t=true).
  set (pair:=fun r:Row=>exists t,r=2::t /\ AnyRow false (m+1) t).
  assert (a:Counted big (Raw false (m+2))).
  { refine (card_map _ _ _ (raise 1) (valid_count false (m+2)) _ _ _).
    - intros r h. change (mass r=m+2 /\ legal false 2 r=true) in h.
      destruct (nonempty_row _ _ (proj1 h) (ltac:(lia))) as [x [t ->]].
      rewrite mass_step,legal_step in h.
      exists (1+x),t. cbn [raise]. rewrite mass_step. repeat split;try lia;exact (proj2 (proj2 h)).
    - intros [|x t] [|y u] _ _ e;cbn [raise] in e;try congruence.
      injection e as p q. f_equal;[lia|exact q].
    - intros r [x [t [e [k [h q]]]]]. subst r. rewrite mass_step in h.
      exists (x-1::t). split.
      + change (mass (x-1::t)=m+2 /\ legal false 2 (x-1::t)=true).
        rewrite mass_step,legal_step. split;[lia|split;[lia|exact q]].
      + cbn [raise]. f_equal. lia. }
  assert (b:Counted pair (Raw false (m+1))).
  { refine (card_map _ _ _ (cons 2) (valid_count false (m+1)) _ _ _).
    - intros t h. exists t. tauto.
    - intros;congruence.
    - intros r [t [-> h]]. exists t. tauto. }
  refine (card_unique _ _ _ (valid_count false (m+3)) _).
  refine (card_plus _ _ _ _ _ a b _ _).
  - intros r [x [t [e [l _]]]] [u [f _]]. subst r. injection f as z _. lia.
  - intro r. change (mass r=m+3 /\ legal false 2 r=true <-> big r \/ pair r).
    split.
    + intros [e h]. destruct (nonempty_row _ _ e (ltac:(lia))) as [x [t ->]].
      apply legal_step in h. destruct (Nat.eq_dec x 2) as [->|u].
      * rewrite mass_step in e. right. exists t. split;[reflexivity|].
        change (mass t=m+1 /\ legal false 2 t=true). split;[lia|exact (proj2 h)].
      * left. exists x,t. repeat split;try assumption;try lia;exact (proj2 h).
    + intros [[x [t [e [l [w q]]]]]|[t [e h]]];subst r.
      * split;[exact w|apply legal_step;split;[lia|exact q]].
      * change (mass t=m+1 /\ legal false 2 t=true) in h.
        rewrite mass_step,legal_step. split;[lia|split;[lia|exact (proj2 h)]].
Qed.

Theorem path_law : PathLaw.
Proof.
  intro m. unfold eqN,off,successor.
  assert (step:forall n,Raw false (S n)=fib n /\ Raw false (S (S n))=fib (S n)).
  { induction n as [|n [l r]];[split;reflexivity|].
    split;[exact r|]. pose proof (path_step n) as p.
    replace (n+1) with (S n) in p by lia.
    replace (n+2) with (S (S n)) in p by lia.
    replace (n+3) with (S (S (S n))) in p by lia.
    rewrite p,l,r. reflexivity. }
  exact (proj1 (step m)).
Qed.

Lemma double_info r : mass (doubleAll r)=2*mass r /\ oddCount (doubleAll r)=0 /\
      stamp (doubleAll r)=0 /\ evenHalf (doubleAll r)=r.
Proof.
  induction r as [|x t ih];[repeat split;reflexivity|].
  change (mass (2*x::doubleAll t)=2*mass (x::t) /\ oddCount (2*x::doubleAll t)=0 /\
      stamp (2*x::doubleAll t)=0 /\ evenHalf (2*x::doubleAll t)=x::t).
  destruct ih as [a [b [c d]]]. pose proof (halves (2*x)).
  rewrite !mass_step. cbn [oddCount stamp evenHalf].
  replace (2*x mod 2) with 0 by lia. replace (2*x/2) with x by lia.
  rewrite d. cbn [Nat.eqb]. repeat split;try reflexivity;lia.
Qed.

Lemma double_valid r o : forall d, legal o (2*d) (doubleAll r)=true <-> legal o d r=true.
Proof.
  induction r as [|x t ih];intro d;[reflexivity|].
  change (legal o (2*d) (2*x::doubleAll t)=true <-> legal o d (x::t)=true).
  rewrite !legal_step. destruct o;rewrite ih;intuition lia.
Qed.

Lemma all_even r (u:oddCount r=0) : doubleAll (evenHalf r)=r /\ stamp r=0.
Proof.
  induction r as [|x t ih];[split;reflexivity|].
  cbn [oddCount] in u. destruct ih as [e s];[lia|].
  assert (p:x mod 2<>1) by lia.
  cbn [evenHalf stamp]. rewrite (proj2 (Nat.eqb_neq _ _) p),s.
  split;[|reflexivity]. change (2*(x/2)::doubleAll (evenHalf t)=x::t).
  rewrite e. f_equal. pose proof (halves x). lia.
Qed.

Lemma bad_count k : Counted (bad k) (Rejected off k).
Proof.
  destruct (lone_count off k) as [v [w [z u]]]. exists v. split;[exact w|]. split;[exact z|].
  intro r. rewrite u. unfold bad,AnyRow,Room,lit,off,successor,times,two,eqN,eqB,both. tauto.
Qed.

Lemma bad_big k : Counted (fun r=>bad (S k) r /\ Lead 4 r) (Rejected off k).
Proof.
  refine (card_map _ _ _ (raise 2) (bad_count k) _ _ _).
  - intros r [a [b c]]. destruct (nonempty_row _ _ a (ltac:(lia))) as [x [t ->]].
    rewrite mass_step in a. apply legal_step in b. cbn [oddCount] in c.
    unfold bad. cbn [raise]. rewrite mass_step,legal_step.
    cbn [Lead oddCount]. pose proof (halves x). pose proof (halves (2+x)).
    split;[split;[lia|split;[split;[lia|exact (proj2 b)]|lia]]|lia].
  - intros [|x t] [|y u] _ _ e;cbn [raise] in e;try congruence.
    injection e as a b. f_equal;[lia|exact b].
  - intros r [[a [b c]] p]. destruct (nonempty_row _ _ a (ltac:(lia))) as [x [t ->]].
    rewrite mass_step in a. apply legal_step in b. cbn [oddCount] in c. cbn [Lead] in p.
    exists (x-2::t). split.
    + unfold bad. rewrite mass_step,legal_step. cbn [oddCount].
      pose proof (halves x). pose proof (halves (x-2)).
      split;[lia|split;[split;[lia|exact (proj2 b)]|lia]].
    + cbn [raise]. f_equal. lia.
Qed.

Lemma bad_two k : Counted (fun r=>bad (S k) r /\ ~Lead 3 r) (Rejected off k).
Proof.
  refine (card_map _ _ _ (cons 2) (bad_count k) _ _ _).
  - intros r [a [b c]]. unfold bad. rewrite mass_step,legal_step. cbn [oddCount Lead].
    split;[split;[lia|split;[split;[lia|exact b]|change (0+oddCount r=1);lia]]|lia].
  - intros;congruence.
  - intros r [[a [b c]] p]. destruct (nonempty_row _ _ a (ltac:(lia))) as [x [t ->]].
    rewrite mass_step in a. apply legal_step in b. cbn [oddCount] in c. cbn [Lead] in p.
    assert (x=2) by lia. subst x. change (0+oddCount t=1) in c.
    exists t. split;[split;[lia|split;[exact (proj2 b)|lia]]|reflexivity].
Qed.

Lemma bad_three k : Counted (fun r=>bad (S k) r /\ Lead 3 r /\ ~Lead 4 r) (size (words k)).
Proof.
  assert (w:Counted (fun r=>mass r=k /\ legal false 1 r=true) (size (words k))).
  { exists (words k). split;[exact (distinct_law k)|]. split;[reflexivity|intro r;exact (word_law k r)]. }
  refine (card_map _ _ _ (fun r=>3::doubleAll r) w _ _ _).
  - intros r [a b]. destruct (double_info r) as [m [z _]].
    unfold bad. rewrite mass_step,legal_step. cbn [Lead].
    split.
    + split;[lia|]. split;[split;[lia|exact (proj2 (double_valid r false 1) b)]|].
      change (1+oddCount (doubleAll r)=1). lia.
    + lia.
  - intros r s _ _ e. injection e as t. apply (f_equal evenHalf) in t.
    rewrite (proj2 (proj2 (proj2 (double_info r)))),(proj2 (proj2 (proj2 (double_info s)))) in t. exact t.
  - intros r [[a [b c]] [p q]]. destruct (nonempty_row _ _ a (ltac:(lia))) as [x [t ->]].
    rewrite mass_step in a. apply legal_step in b. cbn [Lead] in p,q.
    assert (x=3) by lia. subst x. change (1+oddCount t=1) in c.
    pose proof (proj1 (all_even t (ltac:(lia)))) as u.
    pose proof (proj1 (double_info (evenHalf t))) as d. rewrite u in d.
    exists (evenHalf t). split;[split;[lia|]|rewrite u;reflexivity].
    apply (proj1 (double_valid _ false 1)). rewrite u. exact (proj2 b).
Qed.

Theorem odd_step_law : OddStepLaw.
Proof.
  intro k.
  assert (a:Counted (fun r=>bad (S k) r /\ ~Lead 4 r) (Rejected off k+size (words k))).
  { refine (card_plus _ _ _ _ _ (bad_two k) (bad_three k) _ _).
    - intros r [_ l] [_ [e _]]. exact (l e).
    - intros [|x t];cbn [Lead];[tauto|]. destruct (le_dec 3 x),(le_dec 4 x);try lia;tauto. }
  assert (s:Counted (bad (S k)) (Rejected off k+(Rejected off k+size (words k)))).
  { refine (card_plus _ _ _ _ _ (bad_big k) a _ _).
    - intros r [_ p] [_ u]. contradiction.
    - intros [|x t];cbn [Lead];[tauto|]. destruct (le_dec 4 x);tauto. }
  pose proof (card_unique _ _ _ (bad_count (S k)) s). unfold eqN,addN,times,two,successor. lia.
Qed.

Theorem marked_law : MarkedLaw.
Proof.
  intros k l. change (2<=k) in l.
  assert (mark:forall n,Rejected off (n+2)=(n+3)*2^n).
  { induction n as [|n ih];[reflexivity|].
    pose proof (odd_step_law (n+2)) as e. pose proof (divider_law (S n)) as d.
    unfold eqN,addN,times,two,successor in e. unfold eqN,power,successor in d.
    replace (n+2) with (S (S n)) in ih,e by lia.
    replace (S n+2) with (S (S (S n))) by lia. rewrite e,ih,d,Nat.pow_succ_r by lia. nia. }
  specialize (mark (k-2)). replace (k-2+2) with k in mark by lia.
  replace (k-2+3) with (S k) in mark by lia. exact mark.
Qed.

Theorem order_law : OrderLaw.
Proof.
  intros k l.
  assert (w:Raw off (Room k)=size (Wins off k)+Rejected off k) by exact (split_law off k).
  assert (t:Raw off (Room k)=fib (2*k)) by exact (path_law (2*k)).
  assert (s:Rejected off k=S k*2^(k-2)) by exact (marked_law k l).
  change (size (Wins off k)=fib (2*k)-S k*2^(k-2)). lia.
Qed.

Lemma min_down r x y (le:x<=y) (h:legal true y r=true) : legal true x r=true.
Proof.
  destruct r as [|a t];[reflexivity|].
  apply legal_step in h. apply legal_step. split;[lia|exact (proj2 h)].
Qed.

Lemma insert_ok r : forall d v,legal true d r=true -> d<=v -> legal true d (insertAt v r)=true.
Proof.
  induction r as [|a t ih];intros d v h l.
  - apply legal_step. split;[exact l|reflexivity].
  - apply legal_step in h. cbn [insertAt]. destruct (a<?v) eqn:cmp.
    + apply Nat.ltb_lt in cmp. apply legal_step. split;[exact (proj1 h)|].
      exact (ih a v (proj2 h) (ltac:(lia))).
    + apply Nat.ltb_ge in cmp. apply legal_step. split;[exact l|].
      apply legal_step. split;[exact cmp|exact (proj2 h)].
Qed.

Lemma insert_info r v (odd:v mod 2=1) :
    mass (insertAt v r)=v+mass r /\ oddCount (insertAt v r)=1+oddCount r /\
    stamp (insertAt v r)=v+stamp r /\ evenHalf (insertAt v r)=evenHalf r.
Proof.
  induction r as [|x t ih].
  - cbn [insertAt]. rewrite mass_step. cbn [oddCount stamp evenHalf]. rewrite odd. repeat split;reflexivity.
  - cbn [insertAt]. destruct (x<?v).
    + rewrite !mass_step. cbn [oddCount stamp evenHalf].
      destruct ih as [a [b [c d]]]. rewrite a,b,c,d. repeat split;try reflexivity;lia.
    + rewrite mass_step. cbn [oddCount stamp evenHalf]. rewrite odd. repeat split;reflexivity.
Qed.

Lemma remove_info r : forall d,legal true d r=true -> oddCount r=1 ->
    d<=stamp r /\ stamp r mod 2=1 /\ legal true d (doubleAll (evenHalf r))=true /\
    insertAt (stamp r) (doubleAll (evenHalf r))=r.
Proof.
  induction r as [|x t ih];intros d h p;[discriminate|].
  apply legal_step in h. cbn [oddCount] in p. pose proof (halves x).
  destruct (Nat.eq_dec (x mod 2) 1) as [odd|odd].
  - destruct (all_even t (ltac:(lia))) as [ev key].
    cbn [stamp evenHalf]. rewrite odd. cbn [Nat.eqb]. rewrite key,Nat.add_0_r,ev.
    split;[exact (proj1 h)|]. split;[exact odd|]. split.
    + exact (min_down t d x (proj1 h) (proj2 h)).
    + destruct t as [|y u];[reflexivity|].
      assert (x<=y) by exact (proj1 (proj1 (legal_step true x y u) (proj2 h))).
      cbn [insertAt]. rewrite (proj2 (Nat.ltb_ge y x) (ltac:(lia))). reflexivity.
  - destruct (ih x (proj2 h) (ltac:(lia))) as [l [q [v e]]].
    cbn [stamp evenHalf]. rewrite (proj2 (Nat.eqb_neq _ _) odd),Nat.add_0_l.
    assert (a:doubleAll (x/2::evenHalf t)=x::doubleAll (evenHalf t)).
    { change (2*(x/2)::doubleAll (evenHalf t)=x::doubleAll (evenHalf t)). f_equal. lia. }
    rewrite a. assert (x<stamp t) as lt by (pose proof (halves (stamp t));lia).
    split;[lia|]. split;[exact q|]. split.
    + apply legal_step. split;[exact (proj1 h)|exact v].
    + cbn [insertAt]. rewrite (proj2 (Nat.ltb_lt _ _) lt),e. reflexivity.
Qed.

Theorem insert_law : InsertLaw.
Proof.
  intros k j r lt old. change (j<k) in lt.
  destruct (proj1 (to_forms true 1 j r (ltac:(lia))) old) as [m q].
  assert (odd:S (2*(k-j)) mod 2=1) by (pose proof (halves (S (2*(k-j))));lia).
  assert (lower:2<=S (2*(k-j))) by lia.
  destruct (insert_info (doubleAll r) _ odd) as [x [y [z u]]].
  destruct (double_info r) as [a [b [c d]]]. split.
  - split.
    + apply (proj2 (to_lone _ _ _)).
      change ((mass (insertAt (S (2*(k-j))) (doubleAll r))=S (2*k) /\
        legal true 2 (insertAt (S (2*(k-j))) (doubleAll r))=true) /\
        oddCount (insertAt (S (2*(k-j))) (doubleAll r))=1).
      split;[split;[lia|exact (insert_ok _ _ _ (proj2 (double_valid r true 1) q) lower)]|lia].
    + change (stamp (insertAt (S (2*(k-j))) (doubleAll r))=S (2*(k-j))). lia.
  - exact (eq_trans u d).
Qed.

Lemma lone_back k r (p:In r (Lone lit k)) :
    2<=stamp r /\ stamp r mod 2=1 /\ legal true 1 (evenHalf r)=true /\
    insertAt (stamp r) (doubleAll (evenHalf r))=r /\ S (2*k)=stamp r+2*mass (evenHalf r).
Proof.
  destruct (proj1 (to_lone _ _ _) p) as [[a b] c].
  destruct (remove_info r 2 b c) as [l [q [v e]]].
  pose proof (proj1 (insert_info (doubleAll (evenHalf r)) (stamp r) q)) as m.
  rewrite e,(proj1 (double_info _)) in m. change (mass r=S (2*k)) in a.
  split;[exact l|]. split;[exact q|]. split;[exact (proj1 (double_valid _ true 1) v)|].
  split;[exact e|lia].
Qed.

Theorem remove_law : RemoveLaw.
Proof.
  intros k j r l p.
  destruct (lone_back k r (proj1 p)) as [h [_ [q [e m]]]].
  assert (w:stamp r=S (2*(k-j))) by exact (proj2 p). change (j<k) in l.
  rewrite w in e. split;[|exact e]. apply (proj2 (to_forms true 1 _ _ (ltac:(lia)))). split;[lia|exact q].
Qed.

Lemma one_slice k j (l:j<k) : Counted (Hole k j) (Part j).
Proof.
  assert (a:Counted (fun r=>In r (Forms lit one j)) (Part j)).
  { exists (Forms lit one j). split;[apply form_distinct|]. split;[reflexivity|intro;reflexivity]. }
  refine (card_map _ _ _ (Make k j) a _ _ _).
  - intros r h. exact (proj1 (insert_law k j r l h)).
  - intros r s h v e. apply (f_equal evenHalf) in e.
    assert (q:evenHalf (Make k j r)=r) by exact (proj2 (insert_law k j r l h)).
    assert (w:evenHalf (Make k j s)=s) by exact (proj2 (insert_law k j s l v)).
    congruence.
  - intros r p. exists (evenHalf r). exact (remove_law k j r l p).
Qed.

Lemma slice_count k t (l:t<=k) :
    Counted (fun r=>exists j,j<t /\ Hole k j r) (Suffix t).
Proof.
  induction t as [|t ih].
  - exists []. split;[constructor|]. split;[reflexivity|]. intro r. split.
    + contradiction.
    + intros [j [h _]]. lia.
  - specialize (ih (ltac:(lia))).
    refine (card_plus _ _ _ _ _ ih (one_slice k t l) _ _).
    + intros r [j [e h]] g.
      assert (v:stamp r=S (2*(k-j))) by exact (proj2 h).
      assert (z:stamp r=S (2*(k-t))) by exact (proj2 g). lia.
    + intro r. split.
      * intros [j [e h]]. destruct (Nat.eq_dec j t) as [->|q];[right;exact h|].
        left. exists j. split;[lia|exact h].
      * intros [[j [e h]]|h];[exists j|exists t];split;try lia;assumption.
Qed.

Theorem odd_sum_law : OddSumLaw.
Proof.
  intro k. refine (card_unique _ _ _ _ (slice_count k k (Nat.le_refl _))).
  exists (Lone lit k). split;[apply NoDup_filter;apply form_distinct|].
  split;[reflexivity|]. intro r. split.
  - intro p. destruct (lone_back _ _ p) as [a [b [_ [_ m]]]].
    exists (mass (evenHalf r)). split;[lia|]. split;[exact p|].
    change (stamp r=S (2*(k-mass (evenHalf r)))). lia.
  - intros [j [_ h]]. exact (proj1 h).
Qed.

Theorem family_law : FamilyLaw.
Proof.
  intro k.
  assert (a:Part (Room k)=Part (2*k)+Raw lit (Room k)) by exact (unit_law (2*k)).
  assert (b:Raw lit (Room k)=Manuals k+Rejected lit k) by exact (split_law lit k).
  assert (c:Rejected lit k=Suffix k) by exact (odd_sum_law k).
  change (Manuals k=Part (Room k)-Part (2*k)-Suffix k). lia.
Qed.

Theorem tag_law : TagLaw.
Proof.
  intros k b. pose proof (family_law k) as e. unfold eqN in e. rewrite <- e. exact (RunNames.bits_law _ _).
Qed.

Lemma insert_preserves r x i :
    mass (insertAt x r)=x+mass r /\ oddCount (insertAt x r)=x mod 2+oddCount r /\
    copies i (insertAt x r)=(if x=?i then 1 else 0)+copies i r.
Proof.
  induction r as [|y t ih].
  - cbn [insertAt]. repeat split;reflexivity.
  - cbn [insertAt]. destruct (y<?x).
    + rewrite !mass_step. cbn [oddCount copies]. lia.
    + repeat split;reflexivity.
Qed.

Lemma sorting r (h:legal false 2 r=true) :
    mass (sorted r)=mass r /\ oddCount (sorted r)=oddCount r /\
    legal true 2 (sorted r)=true /\ Reorder r (sorted r).
Proof.
  induction r as [|x t ih].
  - split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|intro;reflexivity].
  - destruct (proj1 (legal_step _ _ _ _) h) as [l p]. destruct (ih p) as [a [b [c d]]].
    cbn [sorted]. pose proof (insert_preserves (sorted t) x 0) as v.
    split;[rewrite (proj1 v),mass_step,a;reflexivity|].
    split;[rewrite (proj1 (proj2 v)),b;reflexivity|].
    split;[exact (insert_ok _ _ _ c l)|]. intro i. specialize (d i). unfold eqN in *.
    rewrite (proj2 (proj2 (insert_preserves _ _ i))). cbn [copies]. rewrite d. reflexivity.
Qed.

Lemma missing_small r : forall d i,i<d -> legal true d r=true -> copies i r=0.
Proof.
  induction r as [|x t ih];intros d i l h;[reflexivity|].
  apply legal_step in h. cbn [copies].
  rewrite (proj2 (Nat.eqb_neq x i) (ltac:(lia))),(ih x i (ltac:(lia)) (proj2 h)). reflexivity.
Qed.

Lemma rigid r : forall d t,legal true d r=true -> legal true d t=true -> Reorder r t -> r=t.
Proof.
  induction r as [|x v ih];intros d [|y z] l h m;unfold Reorder,allN,eqN in m.
  - reflexivity.
  - specialize (m y). cbn [copies] in m. rewrite Nat.eqb_refl in m. lia.
  - specialize (m x). cbn [copies] in m. rewrite Nat.eqb_refl in m. lia.
  - apply legal_step in l,h.
    assert (eq:x=y).
    { destruct (lt_dec x y) as [p|p].
      - specialize (m x). cbn [copies] in m.
        rewrite Nat.eqb_refl,(proj2 (Nat.eqb_neq y x) (ltac:(lia))),(missing_small z y x p (proj2 h)) in m. lia.
      - destruct (lt_dec y x) as [g|g];[|lia].
        specialize (m y). cbn [copies] in m.
        rewrite Nat.eqb_refl,(proj2 (Nat.eqb_neq x y) (ltac:(lia))),(missing_small v x y g (proj2 l)) in m. lia. }
    subst y. f_equal. apply (ih x z (proj2 l) (proj2 h)).
    intro i. specialize (m i). cbn [copies] in m. unfold eqN. lia.
Qed.

Theorem canonical_law : CanonicalLaw.
Proof.
  intros k r h. destruct (proj1 (list_law _ _ _) h) as [[m p] u].
  destruct (sorting r p) as [a [b [c d]]]. split;[|exact d].
  apply (proj2 (list_law _ _ _)). split;[split;[exact (eq_trans a m)|exact c]|].
  rewrite b. exact u.
Qed.

Theorem rigid_law : RigidLaw.
Proof.
  intros k r t h g m. exact (rigid r 2 t (proj2 (proj1 (proj1 (list_law _ _ _) h)))
     (proj2 (proj1 (proj1 (list_law _ _ _) g))) m).
Qed.

Theorem quotient_law : QuotientLaw.
Proof.
  intros k r t h g. destruct (canonical_law _ _ h) as [a b].
  destruct (canonical_law _ _ g) as [c d]. split.
  - intros eq i. unfold equalRow in eq.
    exact (eq_trans (b i) (eq_trans (f_equal (copies i) eq) (eq_sym (d i)))).
  - intro m. apply (rigid_law _ _ _ a c). intro i.
    exact (eq_trans (eq_sym (b i)) (eq_trans (m i) (d i))).
Qed.

Lemma plain_of r (h:legal true 2 r=true) : legal false 2 r=true.
Proof.
  induction r as [|x t ih];[reflexivity|]. apply legal_step in h. apply legal_step.
  split;[exact (proj1 h)|]. exact (ih (min_down t 2 x (proj1 h) (proj2 h))).
Qed.

Theorem return_law : ReturnLaw.
Proof.
  intros k r h. destruct (proj1 (list_law _ _ _) h) as [[m p] u].
  assert (g:member (Wins off k) r).
  { apply (proj2 (list_law _ _ _)). exact (conj (conj m (plain_of _ p)) u). }
  destruct (canonical_law _ _ g) as [a b].
  split;[exact g|]. apply (rigid_law _ _ _ a h). intro i. exact (eq_sym (b i)).
Qed.

Lemma col_count m d (h:0<d) :
    Counted (fun r=>mass r=m /\ legal true d r=true) (Column m d).
Proof.
  exists (Forms true d m). split;[apply form_distinct|].
  split;[reflexivity|intro r;apply to_forms;lia].
Qed.

Theorem coin_law : CoinLaw.
Proof.
  intros m d hd le. change (0<d) in hd. change (d<=m) in le.
  set (exactHead:=fun r:Row=>exists t,r=d::t /\ mass t=m-d /\ legal true d t=true).
  assert (w:Counted exactHead (Column (m-d) d)).
  { refine (card_map _ _ _ (cons d) (col_count (m-d) d hd) _ _ _).
    - intros t h. exists t. tauto.
    - intros;congruence.
    - intros r [t [-> h]]. exists t. tauto. }
  refine (card_unique _ _ _ (col_count m d hd) _).
  refine (card_plus _ _ _ _ _ (col_count m (S d) (ltac:(lia))) w _ _).
  - intros r [_ p] [t [-> _]]. apply legal_step in p. lia.
  - intro r. split.
    + intros [e h]. destruct (nonempty_row _ _ e (ltac:(lia))) as [x [t ->]].
      apply legal_step in h. destruct (Nat.eq_dec x d) as [->|v].
      * rewrite mass_step in e. right. exists t. split;[reflexivity|split;[lia|exact (proj2 h)]].
      * left. split;[exact e|apply legal_step;split;[lia|exact (proj2 h)]].
    + intros [[e h]|[t [-> [l q]]]].
      * split;[exact e|exact (min_down _ d (S d) (ltac:(lia)) h)].
      * rewrite mass_step,legal_step. split;[lia|split;[lia|exact q]].
Qed.

Theorem table_law : TableLaw.
Proof.
  intros n m d _ l _. unfold Cell,both,implies,eqN,leN,ltN,minus,successor,addN,zero,one.
  split;[intros ->;reflexivity|]. intro pos. split;[|exact (coin_law _ _ l)].
  intro hi. refine (card_unique _ _ _ (col_count m d l) _).
  exists []. split;[constructor|]. split;[reflexivity|].
  intro r. split;[contradiction|].
  intros [e h]. destruct (nonempty_row _ _ e pos) as [x [t ->]].
  rewrite mass_step in e. apply legal_step in h. lia.
Qed.

Lemma grid_equal n g (h:Table n g) t : forall m d,
    m<=n -> 0<d -> d<=S n -> m+(S n-d)<t -> g m d=Column m d.
Proof.
  induction t as [|t ih];intros m d low pos high fuel;[lia|].
  pose proof (h m d low pos high) as a.
  pose proof (table_law n m d low pos high) as b.
  unfold Cell,both,implies,ltN,leN,zero,eqN,addN,minus,successor in a,b.
  destruct (Nat.eq_dec m 0) as [q|q];[intuition lia|].
  destruct (lt_dec m d) as [s|s];[intuition lia|].
  assert (l:g m (S d)=Column m (S d)) by (apply ih;lia).
  assert (r:g (m-d) d=Column (m-d) d) by (apply ih;lia). intuition lia.
Qed.

Theorem cell_law : CellLaw.
Proof.
  intros n g m d h low pos high.
  exact (grid_equal n g h (S (m+(S n-d))) m d low pos high (Nat.lt_succ_diag_r _)).
Qed.

Theorem read_law : ReadLaw.
Proof.
  intros k g h. assert (top:Room k=S (2*k)) by reflexivity.
  assert (good:forall i,i<=Room k -> g i one=Part i).
  { intros i hi. exact (cell_law _ _ _ _ h hi (Nat.lt_0_succ 0) (ltac:(change (1<=S (Room k));lia))). }
  assert (lower:forall t,t<=k -> addUp (fun j=>g j one) t=Suffix t).
  { induction t as [|i ih];intro l;[reflexivity|].
    change (addUp (fun j=>g j one) i+g i one=Suffix i+Part i).
    rewrite good,ih by lia. reflexivity. }
  change (Manuals k=g (Room k) one-g (2*k) one-addUp (fun j=>g j one) k).
  rewrite (good (Room k) (Nat.le_refl _)),(good (2*k) (ltac:(lia))),(lower k (Nat.le_refl _)).
  exact (family_law k).
Qed.

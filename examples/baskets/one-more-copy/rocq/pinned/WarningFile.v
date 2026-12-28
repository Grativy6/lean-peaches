From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime SlotRepair.

Definition Seven : nat :=
addN six one
.

Definition Nine : nat :=
addN Seven two
.

Definition Budgeted : nat -> nat -> Mark -> bool -> nat -> nat -> Prop :=
fun k n l mode p a => both (leN p n) (both (leN a k)
   (implies (eqB mode lit) (leN p (Free n l))))
.

Definition Run : nat -> nat -> View -> bool -> nat -> Mark -> nat -> nat -> Prop :=
fun k n w mode z l p a => both (Budgeted k n l mode p a)
   (eqN (Score k n w l p a) z)
.

Definition Reach : nat -> nat -> View -> bool -> nat -> Prop :=
fun k n w mode z => someRead (fun l => someN (fun p => someN (fun a =>
    Run k n w mode z l p a)))
.

Definition Wanted : nat -> Prop :=
fun z => both (ltN z (power four)) (neN z six)
.

Definition EveryCode : nat -> nat -> View -> bool -> Prop :=
fun k n w mode => allN (fun z => iffP (Reach k n w mode z) (Wanted z))
.

Definition Probes : nat -> nat -> View -> bool -> Prop :=
fun k n w mode => both (Reach k n w mode two)
  (both (Reach k n w mode Seven) (Reach k n w mode Nine))
.

Definition Stock : nat -> nat -> View -> Prop :=
fun k n w => both (leN two (Bad n w))
   (both (ltN (Bad n w) (Missing k n w))
    (leN (addN (addN k (Bad n w)) two) (addN n (Missing k n w))))
.

Definition Works : nat -> nat -> bool -> Prop :=
fun k n mode => someMap (fun w => EveryCode k n w mode)
.

Definition Pin : nat -> Mark :=
fun i j => sameN i j
.

Definition Tighten : Mark -> nat -> Mark :=
fun l i j => orB (l j) (sameN i j)
.

Definition Blanks : nat -> View :=
fun k i => choose (below i two) zero (successor k)
.

Definition OneWitness : nat -> View :=
fun k i => choose (sameN i two) one (Blanks k i)
.

Definition After : nat -> Mark :=
fun b i => notB (below i b)
.

Definition ExceptThird : Mark :=
fun i => notB (sameN i two)
.

Definition OnlyLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun mode => allN (fun z =>
  implies (Reach k n w mode z) (Wanted z))))))
.

Definition ForgetLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun z =>
  implies (Reach k n w lit z) (Reach k n w off z)))))
.

Definition GapLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l =>
  leN (Gaps k n w l) (addN (Free n l) (Missing k n w))))))
.

Definition WasteLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l =>
  implies (eqB (Blocked n w l) lit)
    (leN (addN (addN k (Free n l)) one) (addN n (Gaps k n w l)))))))
.

Definition SevenLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun mode =>
  implies (Reach k n w mode Seven) (leN two (Bad n w))))))
.

Definition NineLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun mode =>
  implies (Reach k n w mode Nine)
    (both (ltN (Bad n w) (Missing k n w))
     (leN (addN (addN k (Bad n w)) two) (addN n (Missing k n w))))))))
.

Definition TwoLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  implies (Reach k n w lit two) (ltN (Missing k n w) k))))
.

Definition SingleLaw : Prop :=
allN (fun n => allMap (fun w => allN (fun i =>
  implies (ltN i n) (implies (eqN (w i) zero) (eqB (Blocked n w (Pin i)) lit)))))
.

Definition TightenLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun i =>
  implies (ltN i n) (implies (eqN (w i) zero) (implies (eqB (Blocked n w l) off)
    (both (eqB (Blocked n w (Tighten l i)) lit)
       (both (eqN (Free n l) (successor (Free n (Tighten l i))))
             (eqN (Gaps k n w l) (Gaps k n w (Tighten l i))))))))))))
.

Definition ThirdLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun mode =>
  implies (both (Reach k n w mode two) (Reach k n w mode Seven)) (Reach k n w mode three)))))
.

Definition GateLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun mode =>
  iffP (EveryCode k n w mode) (Probes k n w mode)))))
.

Definition FileLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (EveryCode k n w off) (Stock k n w))))
.

Definition PairLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (EveryCode k n w off)
    (both (Reach k n w off Seven) (Reach k n w off Nine)))))
.

Definition BlankLaw : Prop :=
allN (fun k => allN (fun n =>
  implies (leN three k) (implies (leN four n) (EveryCode k n (Blanks k) off))))
.

Definition SimpleLaw : Prop :=
allN (fun k => allN (fun n =>
  iffP (Works k n off) (both (leN three k) (leN four n))))
.

Definition WitnessLaw : Prop :=
allN (fun k => allN (fun n =>
  implies (leN four k) (implies (leN five n) (EveryCode k n (OneWitness k) lit))))
.

Definition UsableLaw : Prop :=
allN (fun k => allN (fun n =>
  iffP (Works k n lit) (both (leN four k) (leN five n))))
.

Definition ControlLaw : Prop :=
both (EveryCode three four (Blanks three) off) (deny (EveryCode three four (Blanks three) lit))
.

Theorem only_law : OnlyLaw.
Proof.
  intros k n w mode z [l [p [a [_ e]]]]. change (Score k n w l p a=z) in e.
  subst z. split;[apply SlotRepair.range_law|apply absent_law].
Qed.

Theorem forget_law : ForgetLaw.
Proof.
  intros k n w z [l [p [a [[f [g _]] e]]]]. exists l,p,a.
  split;[|exact e]. split;[exact f|]. split;[exact g|intro;discriminate].
Qed.

Lemma complement n (s:Mark) : size n (fun i => negb (s i)) + size n s=n.
Proof.
  induction n as [|n ih];[reflexivity|]. cbn [size]. destruct (s n);cbn;lia.
Qed.

Theorem gap_law : GapLaw.
Proof.
  intros k n w l.
  pose (old:=Skip n w l). pose (absent:=Skip n w AllSlots).
  assert (cover:Supply k (fun x => old x && negb (absent x)) n (fun i => negb (l i)) w).
  { intros x g h. destruct (proj1 (Bool.andb_true_iff _ _) h) as [a b].
    apply Bool.negb_true_iff in b. destruct (proj1 (missing_law _ _ _ _) b) as [i [v [_ y]]].
    assert (z:l i=false).
    { destruct (l i) eqn:e;[|reflexivity].
      assert (no:Skip n w l x=false).
      { apply missing_law. exists i. split;[exact v|]. split;assumption. }
      exact (False_rect _ (Bool.diff_false_true (eq_trans (eq_sym no) a))). }
    exists i. split;[exact v|]. split;[rewrite z;reflexivity|exact y]. }
  assert (f:size k (fun x => old x && negb (absent x))<=size n (fun i => negb (l i))).
  { apply (proj1 (supply_law _ _ _ _)). exists w. exact cover. }
  assert (sub:EveryQuote.Sub k absent old).
  { intros x g u. apply (skip_mono n w l AllSlots);[intros i a b;reflexivity|exact u]. }
  pose proof (diff k _ _ sub). pose proof (complement n l).
  change (size k old<=n-size n l+size k absent). lia.
Qed.

Lemma bad_index n w l (b:Blocked n w l=true) :
    exists i,i<n /\ l i=true /\ w i=0.
Proof.
  destruct (proj1 (DecisionTime.any_ok _ _) b) as [i [g h]].
  destruct (proj1 (Bool.andb_true_iff _ _) h) as [e x].
  exists i. split;[exact g|]. split;[assumption|apply Nat.eqb_eq;exact x].
Qed.

Theorem waste_law : WasteLaw.
Proof.
  intros k n w l veto. pose (seen:=fun i => l i && negb (Wrong w i)).
  assert (cover:Supply k (fun x => negb (Skip n w l x)) n seen w).
  { intros x bound h. apply Bool.negb_true_iff in h.
    destruct (proj1 (missing_law _ _ _ _) h) as [i [g [y v]]].
    exists i. split;[assumption|]. split;[|assumption]. unfold seen,Wrong. rewrite y,v.
    reflexivity. }
  assert (count:size k (fun x => negb (Skip n w l x))<=size n seen).
  { apply (proj1 (supply_law _ _ _ _)). exists w. exact cover. }
  pose proof (complement k (Skip n w l)) as needed.
  assert (sub:EveryQuote.Sub n seen l).
  { intros i g z. exact (proj1 (proj1 (Bool.andb_true_iff _ _) z)). }
  pose proof (diff _ _ _ sub) as r.
  destruct (bad_index _ _ _ veto) as [i [g [z x]]].
  assert (pos:l i && negb (seen i)=true).
  { unfold seen,Wrong. rewrite z,x. reflexivity. }
  pose proof (rank_lt i n (fun j => l j && negb (seen j)) g pos).
  pose proof (bounded n l). change (k+(n-size n l)+1<=n+size k (Skip n w l)). lia.
Qed.

Theorem seven_law : SevenLaw.
Proof.
  intros k n w mode [l [p [a [_ e]]]].
  destruct (proj1 (decode_law k n w l p a lit lit lit off) e) as [_ [x [y z]]].
  pose proof (gap_law k n w l) as bound.
  unfold eqB,lit,off,below,addN in x,y,z.
  apply Nat.ltb_lt in x,y. apply Nat.ltb_ge in z.
  unfold leN,addN in bound. change (2<=Bad n w). lia.
Qed.

Theorem nine_law : NineLaw.
Proof.
  intros k n w mode [l [p [a [_ e]]]].
  destruct (proj1 (decode_law k n w l p a lit off off lit) e) as [b [x [y z]]].
  pose proof (waste_law k n w l b) as bound.
  unfold eqB,lit,off,below,addN in x,y,z.
  apply Nat.ltb_ge in x,y. apply Nat.ltb_lt in z.
  unfold leN,addN,one in bound.
  change (Bad n w<Missing k n w /\ k+Bad n w+2<=n+Missing k n w). lia.
Qed.

Theorem two_law : TwoLaw.
Proof.
  intros k n w [l [p [a [[_ [_ cap]] e]]]].
  destruct (proj1 (decode_law k n w l p a off lit off off) e) as [_ [x [_ z]]].
  specialize (cap eq_refl). unfold leN in cap. unfold eqB,lit,off,below,addN in x,z.
  apply Nat.ltb_lt in x. apply Nat.ltb_ge in z.
  assert (bound:Gaps k n w l<=k) by apply bounded.
  change (Missing k n w<k). lia.
Qed.

Theorem single_law : SingleLaw.
Proof.
  intros n w i g h. apply DecisionTime.any_ok. exists i. split;[assumption|].
  unfold andB,Pin,sameN,Wrong. rewrite h,Nat.eqb_refl. reflexivity.
Qed.

Lemma toggle_size n i l (p:i<n) (e:l i=false) :
    size n (Tighten l i)=size n l+1.
Proof.
  induction n as [|n ih];[lia|].
  destruct (Nat.eq_dec i n) as [y|y].
  - subst i. assert (same:size n (Tighten l n)=size n l).
    { apply sizes. intros x r. unfold Tighten,orB,sameN.
      rewrite (proj2 (Nat.eqb_neq n x) ltac:(lia)),Bool.orb_false_r. reflexivity. }
    cbn [size]. rewrite same. unfold Tighten,orB,sameN. rewrite e,Nat.eqb_refl. cbn. lia.
  - assert (same:Tighten l i n=l n).
    { unfold Tighten,orB,sameN. rewrite (proj2 (Nat.eqb_neq _ _) y),Bool.orb_false_r. reflexivity. }
    specialize (ih ltac:(lia)). cbn [size]. rewrite same,ih. lia.
Qed.

Theorem tighten_law : TightenLaw.
Proof.
  intros k n w l i g h ok.
  assert (no:l i=false).
  { destruct (l i) eqn:y;[|reflexivity].
    pose proof (proj1 (block_law _ _ _) ok i g y) as bad.
    apply good_iff in bad. exfalso. exact (bad h). }
  split.
  - apply DecisionTime.any_ok. exists i. split;[assumption|]. unfold andB,Tighten,orB,sameN,Wrong.
    rewrite h,Nat.eqb_refl,Bool.orb_true_r. reflexivity.
  - split.
    + pose proof (toggle_size _ _ _ g no). pose proof (bounded n (Tighten l i)).
      unfold eqN,Free,minus,successor. lia.
    + apply sizes. intros x hx.
      assert (q:Skip n w l x=false <-> Skip n w (Tighten l i) x=false).
      { split;intro a;destruct (proj1 (missing_law _ _ _ _) a) as [j [r [on t]]].
        - apply missing_law. exists j. split;[assumption|]. split;[apply Bool.orb_true_iff;left|];assumption.
        - destruct (proj1 (Bool.orb_true_iff _ _) on) as [p|p].
          + apply missing_law. exists j. split;[assumption|]. split;assumption.
          + apply Nat.eqb_eq in p. subst j. change (w i=S x) in t. change (w i=0) in h. lia. }
      destruct (Skip n w l x),(Skip n w (Tighten l i) x);intuition congruence.
Qed.

Lemma score_at k n w l p a h d f g
    (v:Blocked n w l=h)
    (x:(Free n l+a<Gaps k n w l) <-> d=true)
    (y:(p<Bad n w) <-> f=true)
    (z:(p+a<Missing k n w) <-> g=true) :
    Score k n w l p a=Pack h d f g.
Proof.
  apply decode_law. unfold both,eqB,below,addN. split;[exact v|].
  pose (bool_eq:=fun (a b:bool) => (a=true <-> b=true) -> a=b).
  assert (e:forall a b,bool_eq a b) by (unfold bool_eq;intros [] [];intuition congruence).
  repeat split;apply e;rewrite Nat.ltb_lt;assumption.
Qed.

Lemma none_blocked n w : Blocked n w NoLock=false.
Proof. apply block_law. apply no_lock. Qed.

Lemma n_free n : Free n NoLock=n.
Proof.
  assert (z:size n NoLock=0).
  { induction n as [|n ih];[reflexivity|]. cbn [size]. rewrite ih. reflexivity. }
  unfold Free,minus. rewrite z,Nat.sub_0_r. reflexivity.
Qed.

Lemma stock k n w mode (u:Probes k n w mode) : Stock k n w.
Proof.
  split;[exact (seven_law _ _ _ _ (proj1 (proj2 u)))|exact (nine_law _ _ _ _ (proj2 (proj2 u)))].
Qed.

Theorem third_law : ThirdLaw.
Proof.
  intros k n w mode pre.
  destruct (proj2 pre) as [old [p0 [a0 [_ yes]]]].
  destruct (bad_index _ _ _ (proj1 (proj1 (decode_law k n w old p0 a0 lit lit lit off) yes))) as [i [g [_ bad]]].
  destruct (proj1 pre) as [l [p [a [[pn [ak cap]] e]]]].
  destruct (proj1 (decode_law k n w l p a off lit off off) e) as [safe [x [y z]]].
  destruct (tighten_law k n w l i g bad safe) as [veto [inc eq]].
  pose proof (room_law k n w l (proj1 (block_law _ _ _) safe)) as v.
  unfold eqB,lit,off,below,addN in x,y,z.
  apply Nat.ltb_lt in x. apply Nat.ltb_ge in y,z.
  assert (large:Gaps k n w l<=k) by apply bounded.
  unfold eqN,leN,successor,addN in inc,eq,v,pn,ak.
  exists (Tighten l i),(p-1),(a+1). split.
  - unfold Budgeted,leN,both. split;[lia|]. split;[lia|].
    intro mm. specialize (cap mm). unfold leN in cap. lia.
  - change (Score k n w (Tighten l i) (p-1) (a+1)=Pack true true false false).
    apply score_at;[exact veto| | |];intuition (discriminate || lia).
Qed.

Lemma wide k n w mode (pre:Probes k n w mode) h f g :
    Reach k n w mode (Pack h false f g).
Proof.
  assert (a:2<=Bad n w /\ Bad n w<Missing k n w /\ k+Bad n w+2<=n+Missing k n w)
    by exact (stock _ _ _ _ pre).
  assert (m:Missing k n w<=k) by apply bounded.
  assert (b:Bad n w<=n) by apply bounded.
  assert (zone:exists l,Blocked n w l=h /\ (mode=true -> Bad n w<=Free n l) /\
      Gaps k n w l<=Free n l+(Missing k n w-Bad n w-1)).
  { destruct h.
    - destruct (proj2 (proj2 pre)) as [l [p [v [[_ [_ cap]] e]]]].
      destruct (proj1 (decode_law k n w l p v lit off off lit) e) as [blocked [x [y z]]].
      unfold eqB,lit,off,below,addN in x,y,z.
      apply Nat.ltb_ge in x,y. apply Nat.ltb_lt in z.
      exists l. split;[exact blocked|]. split;[intro eq;specialize (cap eq);unfold leN in cap;lia|lia].
    - assert (u:Gaps k n w NoLock<=k) by apply bounded.
      exists NoLock. split;[apply none_blocked|]. rewrite n_free. split;intros;lia. }
  destruct zone as [l [veto [cap space]]].
  pose (p:=if f then Bad n w-1 else Bad n w).
  pose (u:=if g then Missing k n w-Bad n w-1 else Missing k n w).
  exists l,p,u. split.
  - unfold Budgeted,both,leN. split;[unfold p;destruct f;lia|].
    split;[unfold u;destruct g;lia|]. intro on. specialize (cap on). unfold p. destruct f;lia.
  - apply score_at;[exact veto| | |].
    + unfold u. destruct g;intuition (discriminate || lia).
    + unfold p. destruct f;intuition (discriminate || lia).
    + unfold p,u. destruct f,g;intuition (discriminate || lia).
Qed.

Lemma tight k n w mode (pre:Probes k n w mode) h f :
    Reach k n w mode (Pack h true f true).
Proof.
  assert (yes:Reach k n w mode (Pack h true false false)).
  { destruct h;[exact (third_law k n w mode (conj (proj1 pre) (proj1 (proj2 pre))))|exact (proj1 pre)]. }
  destruct yes as [l [p [a [[pn [ak cap]] e]]]].
  destruct (proj1 (decode_law _ _ _ _ _ _ _ _ _ _) e) as [veto [x [y _]]].
  unfold eqB,lit,off,below,addN in x,y. apply Nat.ltb_lt in x. apply Nat.ltb_ge in y.
  assert (b:2<=Bad n w /\ Bad n w<Missing k n w /\ k+Bad n w+2<=n+Missing k n w)
    by exact (stock _ _ _ _ pre).
  pose (q:=if f then Bad n w-1 else Bad n w).
  pose (v:=Nat.min a (Missing k n w-Bad n w-1)).
  unfold leN in pn,ak. exists l,q,v. split.
  - unfold Budgeted,both,leN. split;[unfold q;destruct f;lia|].
    split;[unfold v;lia|]. intro on. specialize (cap on). unfold leN in cap. unfold q. destruct f;lia.
  - apply score_at;[exact veto| | |].
    + unfold v. intuition (discriminate || lia).
    + unfold q. destruct f;intuition (discriminate || lia).
    + unfold q,v. destruct f;intuition (discriminate || lia).
Qed.

Lemma word z (h:z<16) : exists a b c d,z=Pack a b c d.
Proof.
  destruct z as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|z]]]]]]]]]]]]]]]];try lia.
  - exists false,false,false,false. reflexivity.
  - exists true,false,false,false. reflexivity.
  - exists false,true,false,false. reflexivity.
  - exists true,true,false,false. reflexivity.
  - exists false,false,true,false. reflexivity.
  - exists true,false,true,false. reflexivity.
  - exists false,true,true,false. reflexivity.
  - exists true,true,true,false. reflexivity.
  - exists false,false,false,true. reflexivity.
  - exists true,false,false,true. reflexivity.
  - exists false,true,false,true. reflexivity.
  - exists true,true,false,true. reflexivity.
  - exists false,false,true,true. reflexivity.
  - exists true,false,true,true. reflexivity.
  - exists false,true,true,true. reflexivity.
  - exists true,true,true,true. reflexivity.
Qed.

Theorem gate_law : GateLaw.
Proof.
  intros k n w mode. split.
  - intro all. split.
    + apply all. change (2<16 /\ 2<>6). lia.
    + split;apply all;[change (7<16 /\ 7<>6)|change (9<16 /\ 9<>6)];lia.
  - intros pre z. split;[apply only_law|]. intros [small ne].
    destruct (word z small) as [h [d [f [g e]]]]. subst z.
    destruct d;[|exact (wide _ _ _ _ pre h f g)].
    destruct g;[exact (tight _ _ _ _ pre h f)|].
    destruct h,f.
    + exact (proj1 (proj2 pre)).
    + exact (third_law k n w mode (conj (proj1 pre) (proj1 (proj2 pre)))).
    + exfalso. apply ne. reflexivity.
    + exact (proj1 pre).
Qed.

Lemma every_good k n w : Gaps k n w (Good w)=Missing k n w.
Proof.
  apply sizes. intros x l.
  assert (hit:Skip n w (Good w) x=false <-> Skip n w AllSlots x=false).
  { split;intro yes;destruct (proj1 (missing_law _ _ _ _) yes) as [i [g [_ e]]].
    - apply missing_law. exists i. split;[assumption|]. split;[reflexivity|assumption].
    - apply missing_law. exists i. split;[assumption|]. split;[|assumption].
      apply good_iff. change (w i=S x) in e. lia. }
  destruct (Skip n w (Good w) x),(Skip n w AllSlots x);intuition congruence.
Qed.

Lemma enough_free n w : Free n (Good w)=Bad n w.
Proof.
  pose proof (good_total n w). change (n-size n (Good w)=Bad n w). lia.
Qed.

Lemma all_size n : size n AllSlots=n.
Proof.
  induction n as [|n ih];[reflexivity|]. cbn [size]. rewrite ih. unfold AllSlots,lit. lia.
Qed.

Lemma any_bad n w (h:2<=Bad n w) : exists i,i<n /\ w i=0.
Proof.
  assert (p:0<size n (Wrong w)) by (unfold Bad in h;lia).
  destruct (read_rank n _ 0 p) as [i [l [z _]]].
  exists i. split;[exact l|apply Nat.eqb_eq;exact z].
Qed.

Theorem file_law : FileLaw.
Proof.
  intros k n w. unfold iffP. rewrite (gate_law k n w off). split;[apply stock|].
  intros [a [b c]].
  change (2<=Bad n w) in a. change (Bad n w<Missing k n w) in b.
  change (k+Bad n w+2<=n+Missing k n w) in c.
  assert (lim:Missing k n w<=k) by apply bounded.
  destruct (any_bad _ _ a) as [i [l z]].
  pose proof (none_blocked n w) as none.
  assert (good:Blocked n w (Good w)=false).
  { apply block_law. intros x r h. exact h. }
  assert (all:Blocked n w AllSlots=true).
  { apply DecisionTime.any_ok. exists i. split;[exact l|]. unfold Wrong. rewrite z. reflexivity. }
  assert (f:Free n AllSlots=0) by (unfold Free,minus;rewrite all_size;lia).
  pose proof (every_good k n w) as q. pose proof (enough_free n w) as r.
  destruct (tighten_law k n w NoLock i l z none) as [veto [t _]].
  assert (pin:Free n (Tighten NoLock i)+1=n) by
    (unfold eqN,successor in t;rewrite n_free in t;lia).
  assert (g:Gaps k n w (Tighten NoLock i)<=k) by apply bounded.
  assert (miss:Gaps k n w AllSlots=Missing k n w) by reflexivity.
  assert (cap:forall s p v,p<=n -> v<=k -> Budgeted k n s off p v).
  { intros s p v pn uk. split;[assumption|]. split;[assumption|intro;discriminate]. }
  split.
  - exists (Good w),(Bad n w+1),(Missing k n w-Bad n w-1).
    split;[apply cap;lia|].
    apply (score_at _ _ _ _ _ _ false true false false);[exact good| | |];intuition (discriminate || lia).
  - split.
    + exists AllSlots,(Bad n w-1),(Missing k n w-Bad n w+1). split;[apply cap;lia|].
      apply (score_at _ _ _ _ _ _ true true true false);[exact all| | |];intuition (discriminate || lia).
    + exists (Tighten NoLock i),(Bad n w),(Missing k n w-Bad n w-1). split;[apply cap;lia|].
      apply (score_at _ _ _ _ _ _ true false false true);[exact veto| | |];intuition (discriminate || lia).
Qed.

Theorem pair_law : PairLaw.
Proof.
  intros k n w. split.
  - intro h. exact (proj2 (proj1 (gate_law _ _ _ _) h)).
  - intros [s t]. apply file_law. split;[exact (seven_law _ _ _ _ s)|exact (nine_law _ _ _ _ t)].
Qed.

Lemma blank_val k i : Blanks k i = if lt_dec i 2 then 0 else S k.
Proof.
  unfold Blanks,choose,below,two. destruct (lt_dec i 2) as [h|h].
  - rewrite (proj2 (Nat.ltb_lt _ _) h). reflexivity.
  - rewrite (proj2 (Nat.ltb_ge i 2) ltac:(lia)). reflexivity.
Qed.

Lemma one_val k i : OneWitness k i = if Nat.eq_dec i 2 then 1 else if lt_dec i 2 then 0 else S k.
Proof.
  unfold OneWitness,choose,sameN,two. rewrite blank_val. destruct (Nat.eq_dec i 2) as [h|h].
  - rewrite h,Nat.eqb_refl. reflexivity.
  - rewrite (proj2 (Nat.eqb_neq _ _) h). reflexivity.
Qed.

Lemma pair_bad n w (g:2<=n) (y:forall i,w i=0 <-> i<2) : Bad n w=2.
Proof.
  assert (f:forall i,Wrong w i=(i <? 2)).
  { intro i. unfold Wrong,sameN,zero.
    destruct (Nat.eq_dec (w i) 0) as [e|e].
    - rewrite (proj2 (Nat.ltb_lt _ _) (proj1 (y i) e)),e. reflexivity.
    - rewrite (proj2 (Nat.eqb_neq _ _) e). symmetry. apply Nat.ltb_ge.
      destruct (lt_dec i 2);[exfalso;apply e;apply y|];lia. }
  unfold Bad. induction n as [|n ih];[lia|].
  destruct (Nat.eq_dec n 1) as [e|e].
  - subst n. cbn [size]. rewrite !f. reflexivity.
  - cbn [size]. rewrite ih,f,(proj2 (Nat.ltb_ge n 2) ltac:(lia));lia.
Qed.

Lemma all_gaps k n w l
    (empty:forall i,i<n -> l i=true -> w i=0 \/ k<w i) : Gaps k n w l=k.
Proof.
  assert (gaps:forall x,x<k -> Skip n w l x=true).
  { intros x g. destruct (Skip n w l x) eqn:a;[reflexivity|].
    destruct (proj1 (missing_law _ _ _ _) a) as [i [h [e b]]].
    change (w i=S x) in b. specialize (empty i h e). lia. }
  exact (eq_trans (sizes k (Skip n w l) AllSlots gaps) (all_size _)).
Qed.

Theorem blank_law : BlankLaw.
Proof.
  intros k n f g. change (3<=k) in f. change (4<=n) in g.
  assert (b:Bad n (Blanks k)=2).
  { apply pair_bad;[lia|]. intro i. rewrite blank_val. destruct (lt_dec i 2);lia. }
  assert (m:Missing k n (Blanks k)=k).
  { apply all_gaps. intros i l h. rewrite blank_val. destruct (lt_dec i 2);lia. }
  apply file_law.
  change (2<=Bad n (Blanks k) /\ Bad n (Blanks k)<Missing k n (Blanks k) /\
    k+Bad n (Blanks k)+2<=n+Missing k n (Blanks k)). lia.
Qed.

Theorem simple_law : SimpleLaw.
Proof.
  intros k n. split.
  - intros [w h].
    assert (p:2<=Bad n w /\ Bad n w<Missing k n w /\ k+Bad n w+2<=n+Missing k n w)
      by exact (proj1 (file_law k n w) h).
    assert (m:Missing k n w<=k) by apply bounded. change (3<=k /\ 4<=n). lia.
  - intros [a b]. exists (Blanks k). apply blank_law;assumption.
Qed.

Lemma one_missing k n (g:4<=k) (r:5<=n) : Missing k n (OneWitness k) = k-1.
Proof.
  pose (mask:=Skip n (OneWitness k) AllSlots).
  assert (e:mask 0=false).
  { apply missing_law. exists 2. split;[unfold ltN;lia|]. split;reflexivity. }
  assert (tail:forall i,i<k -> 0<i -> mask i=true).
  { intros i l x. destruct (mask i) eqn:v;[reflexivity|].
    unfold mask in v. destruct (proj1 (missing_law _ _ _ _) v) as [j [_ [_ z]]].
    change (OneWitness k j=S i) in z. rewrite one_val in z.
    destruct (Nat.eq_dec j 2),(lt_dec j 2);lia. }
  assert (cnt:forall a,a<=k -> size a mask=a-1).
  { intro a. induction a as [|a ih];[reflexivity|].
    intro l. cbn [size]. rewrite ih;[|lia]. destruct (Nat.eq_dec a 0) as [z|z].
    - subst a. rewrite e. reflexivity.
    - rewrite tail;lia. }
  exact (cnt k (Nat.le_refl _)).
Qed.

Lemma after_three n (g:3<=n) : Free n (After 3)=3.
Proof.
  assert (h:forall a,3<=a -> size a (After 3)=a-3).
  { intro a. induction a as [|a ih];[lia|]. intro p.
    destruct (Nat.eq_dec a 2) as [z|z];[subst a;reflexivity|].
    assert (y:After 3 a=true).
    { unfold After,notB,below. apply Bool.negb_true_iff,Nat.ltb_ge. lia. }
    cbn [size]. rewrite y,ih;lia. }
  unfold Free,minus. rewrite h;lia.
Qed.

Lemma except_free n (g:3<=n) : Free n ExceptThird=1.
Proof.
  assert (h:forall a,3<=a -> size a ExceptThird=a-1).
  { intro a. induction a as [|a ih];[lia|]. intro p.
    destruct (Nat.eq_dec a 2) as [z|z];[subst a;reflexivity|].
    assert (y:ExceptThird a=true).
    { unfold ExceptThird,notB,sameN,two. apply Bool.negb_true_iff,Nat.eqb_neq. exact z. }
    cbn [size]. rewrite y,ih;lia. }
  unfold Free,minus. rewrite h;lia.
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  intros k n a b. change (4<=k) in a. change (5<=n) in b. pose (w:=OneWitness k).
  assert (bad:Bad n w=2).
  { apply pair_bad;[lia|]. intro i. unfold w. rewrite one_val.
    destruct (Nat.eq_dec i 2),(lt_dec i 2);lia. }
  assert (miss:Missing k n w=k-1) by exact (one_missing k n a b).
  assert (gap:forall l:Mark,l 2=false -> Gaps k n w l=k).
  { intros l h. apply all_gaps. intros i x y. unfold w. rewrite one_val.
    destruct (Nat.eq_dec i 2) as [e|e];[subst i;congruence|]. destruct (lt_dec i 2);lia. }
  assert (after:Blocked n w (After 3)=false).
  { apply block_law. intros i g y. apply good_iff. apply Bool.negb_true_iff in y.
    apply Nat.ltb_ge in y. unfold w. rewrite one_val.
    destruct (Nat.eq_dec i 2),(lt_dec i 2);lia. }
  assert (on:Blocked n w ExceptThird=true).
  { apply DecisionTime.any_ok. exists 0. split;[lia|reflexivity]. }
  destruct (tighten_law k n w NoLock 0 ltac:(unfold ltN;lia) eq_refl (none_blocked _ _))
    as [locked [slots _]].
  assert (r:Free n (Tighten NoLock 0)+1=n) by
    (unfold eqN,successor in slots;rewrite n_free in slots;lia).
  assert (cap:forall l p u,p<=n -> u<=k -> p<=Free n l -> Budgeted k n l lit p u).
  { intros l p u pn uk f. split;[assumption|]. split;[assumption|intro;assumption]. }
  pose proof (after_three n ltac:(lia)) as t. pose proof (except_free n ltac:(lia)) as u.
  pose proof (gap (After 3) eq_refl) as d. pose proof (gap ExceptThird eq_refl) as e.
  assert (f:Gaps k n w (Tighten NoLock 0)<=k) by apply bounded.
  change (EveryCode k n w lit). apply gate_law. split.
  - exists (After 3),3,(k-4). split;[apply cap;lia|].
    apply (score_at _ _ _ _ _ _ false true false false);[exact after| | |];intuition (discriminate || lia).
  - split.
    + exists ExceptThird,1,(k-2). split;[apply cap;lia|].
      apply (score_at _ _ _ _ _ _ true true true false);[exact on| | |];intuition (discriminate || lia).
    + exists (Tighten NoLock 0),2,(k-4). split;[apply cap;lia|].
      apply (score_at _ _ _ _ _ _ true false false true);[exact locked| | |];intuition (discriminate || lia).
Qed.

Theorem usable_law : UsableLaw.
Proof.
  intros k n. split.
  - intros [w h]. pose proof (proj1 (gate_law _ _ _ _) h) as pre.
    assert (p:2<=Bad n w /\ Bad n w<Missing k n w /\ k+Bad n w+2<=n+Missing k n w)
      by exact (stock _ _ _ _ pre).
    assert (t:Missing k n w<k) by exact (two_law _ _ _ (proj1 pre)).
    change (4<=k /\ 5<=n). lia.
  - intros [a b]. exists (OneWitness k). apply witness_law;assumption.
Qed.

Theorem control_law : ControlLaw.
Proof.
  split;[apply blank_law;apply Nat.le_refl|]. intro yes.
  assert (z:Works three four lit) by (exists (Blanks three);assumption).
  pose proof (proj1 (proj1 (usable_law _ _) z)) as bad. change (4<=3) in bad. lia.
Qed.

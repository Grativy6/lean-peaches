From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups OmissionClock.

Definition Pay := Mark -> nat.
Definition eachPay (p:Pay -> Prop) := forall f,p f.
Fixpoint sumN (n:nat) (f:View) : nat :=
  match n with
  | O => 0
  | S k => sumN k f + f k
  end.
Fixpoint splitPay (n:nat) (f:Pay) : nat :=
  match n with
  | O => f (fun _ => false)
  | S k => splitPay k (fun s =>
      f (fun i => if Nat.eq_dec i k then false else s i) +
      f (fun i => if Nat.eq_dec i k then true else s i))
  end.

Definition Bill : Menu -> Menu :=
fun d i x => andB (notB (sameN i zero)) (notB (d x (minus i one)))
.

Definition Rivals : nat -> nat -> Menu -> Menu :=
fun t k d b j => Reads t (Bill d) (successor j) (Trim t k (Bill d) zero b)
.

Definition Early : View -> Mark :=
fun r j => lower (r (successor j)) (r zero)
.

Definition TryFirst : nat -> Mark -> View :=
fun m s => Probe (successor m) FirstOnly zero (fun j => s (minus j one))
.

Definition FitsInside : nat -> Mark -> Mark -> bool :=
fun m a s => notB (anyIndex m (fun j => andB (a j) (notB (s j))))
.

Definition Accepts : nat -> nat -> Menu -> Mark -> bool :=
fun n m g s => anyIndex n (fun b => FitsInside m (g b) s)
.

Definition Survives : nat -> nat -> nat -> Menu -> View -> Prop :=
fun t k m d r => Ends t k (successor m) (Bill d) r FirstOnly
.

Definition Keeps : nat -> nat -> nat -> Menu -> nat -> nat -> Menu -> Prop :=
fun m t k d h l e => allMap (fun r => implies (Order (successor m) r)
  (implies (Survives t k m d r) (Survives h l m e r)))
.

Definition Tests : nat -> nat -> Menu -> nat -> Menu -> Prop :=
fun m n g q c => allN (fun b => implies (ltN b n)
  (eqB (Accepts q m c (g b)) lit))
.

Definition Certificate : nat -> nat -> Menu -> nat -> Menu -> View -> Prop :=
fun m n g q c w => allN (fun b => implies (ltN b n)
   (both (ltN (w b) q) (EveryQuote.Sub m (c (w b)) (g b))))
.

Definition Scope : nat -> Pay -> Prop :=
fun m f => eachMark (fun s => eachMark (fun u =>
   implies (allN (fun j => implies (ltN j m) (eqB (s j) (u j)))) (eqN (f s) (f u))))
.

Definition Blank : View :=
fun _ => zero
.

Definition Fact : nat -> nat :=
fun m => Count zero m Blank
.

Definition Schedule : nat -> nat -> View :=
fun m z => Unrank zero (successor m) Blank z
.

Definition Tally : nat -> Pay -> nat :=
fun m f => sumN (Fact (successor m)) (fun z => f (Early (Schedule m z)))
.

Definition Weight : nat -> Mark -> nat :=
fun m s => times (Fact (size m s)) (Fact (minus m (size m s)))
.

Definition Weighted : nat -> Pay -> nat :=
fun m f => splitPay m (fun s => times (Weight m s) (f s))
.

Definition PayIf : bool -> nat :=
fun b => choose b one zero
.

Definition InBoth : nat -> Mark -> Mark -> nat :=
fun m s u => size m (fun j => andB (s j) (u j))
.

Definition SameStats : nat -> nat -> Menu -> Menu -> Prop :=
fun n m g c =>
   both (allN (fun j => implies (ltN j m)
     (eqN (size n (fun b => g b j)) (size n (fun b => c b j)))))
   (allN (fun a => allN (fun b => implies (ltN a n) (implies (ltN b n)
     (eqN (InBoth m (g a) (g b)) (InBoth m (c a) (c b)))))))
.

Definition Blue : Menu :=
fun x j => bitIf (sameN x zero)
    (orB (sameN j zero) (orB (sameN j one) (sameN j four)))
    (bitIf (sameN x one) (orB (sameN j two) (sameN j three))
      (bitIf (sameN x two) (orB (sameN j one) (orB (sameN j two) (sameN j four)))
        (orB (sameN j three) (sameN j four))))
.

Definition Gold : Menu :=
fun x j => bitIf (sameN x zero)
    (orB (sameN j one) (orB (sameN j two) (sameN j three)))
    (bitIf (sameN x one) (orB (sameN j zero) (sameN j four)) (Blue x j))
.

Definition BlueOnly : Mark -> bool :=
fun s => andB (notB (s one)) (andB (s two) (andB (s three) (notB (s four))))
.

Definition GoldOnly : Mark -> bool :=
fun s => andB (s zero) (andB (notB (s one)) (andB (notB (s three)) (s four)))
.

Definition ApartBit : bool -> bool -> bool :=
fun a b => andB a (notB b)
.

Definition Wins : Menu -> Pay :=
fun d s => PayIf (Accepts four five d s)
.

Definition Joint : bool -> bool -> Pay :=
fun x y s => PayIf (andB (bitIf x (Accepts four five Blue s) (notB (Accepts four five Blue s)))
   (bitIf y (Accepts four five Gold s) (notB (Accepts four five Gold s))))
.

Definition At : nat -> Pay -> Pay :=
fun b f s => times (PayIf (sameN (size five s) b)) (f s)
.

Definition Net : nat :=
times two (times two six)
.

Definition Gross : nat :=
addN Net (addN (times (successor six) (times two six)) (times two (Fact five)))
.

Definition InsideLaw : Prop :=
allN (fun m => eachMark (fun s => eachMark (fun u =>
  iffP (eqB (FitsInside m s u) lit) (EveryQuote.Sub m s u))))
.

Definition WitnessLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun g => eachMark (fun s =>
  iffP (eqB (Accepts n m g s) lit)
    (someN (fun b => both (ltN b n) (EveryQuote.Sub m (g b) s)))))))
.

Definition DecisionLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  implies (Order (successor m) r)
    (iffP (Survives t k m d r) (eqB (Accepts (Ways t k) m (Rivals t k d) (Early r)) lit)))))))
.

Definition ProbeLaw : Prop :=
allN (fun m => eachMark (fun s =>
  both (Order (successor m) (TryFirst m s))
    (allN (fun j => implies (ltN j m) (eqB (Early (TryFirst m s) j) (s j))))))
.

Definition SampleLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun s =>
  iffP (Survives t k m d (TryFirst m s))
    (eqB (Accepts (Ways t k) m (Rivals t k d) s) lit))))))
.

Definition BreakLaw : Prop :=
allN (fun m => allN (fun t => allN (fun k => allMenu (fun d => allN (fun h => allN (fun l => allMenu (fun e => allN (fun b =>
  implies (ltN b (Ways t k))
   (both (Survives t k m d (TryFirst m (Rivals t k d b)))
    (iffP (deny (Survives h l m e (TryFirst m (Rivals t k d b))))
      (eqB (Accepts (Ways h l) m (Rivals h l e) (Rivals t k d b)) off)))))))))))
.

Definition BridgeLaw : Prop :=
allN (fun m => allN (fun t => allN (fun k => allMenu (fun d => allN (fun h => allN (fun l => allMenu (fun e =>
  iffP (Keeps m t k d h l e)
    (Tests m (Ways t k) (Rivals t k d) (Ways h l) (Rivals h l e)))))))))
.

Definition MapLaw : Prop :=
allN (fun m => allN (fun n => allMenu (fun g => allN (fun q => allMenu (fun c =>
  iffP (Tests m n g q c) (someMap (fun w => Certificate m n g q c w)))))))
.

Definition OrdersLaw : Prop :=
allN (fun m =>
  Enumerates zero (successor m) Blank)
.

Definition ScheduleLaw : Prop :=
allN (fun m =>
  both (allN (fun z => implies (ltN z (Fact (successor m)))
     (Order (successor m) (Schedule m z))))
   (allMap (fun r => implies (Order (successor m) r)
     (someN (fun z => both (ltN z (Fact (successor m)))
       (both (Agree (successor m) (Schedule m z) r)
         (allN (fun k => implies (ltN k (Fact (successor m)))
           (implies (Agree (successor m) (Schedule m k) r) (eqN z k))))))))))
.

Definition FactorLaw : Prop :=
allN (fun n =>
  eqN (Fact (successor n)) (times (Fact n) (successor n)))
.

Definition TimeLaw : Prop :=
allN (fun m => allN (fun z =>
  implies (ltN z (Fact (successor m)))
   (eqN (size m (Early (Schedule m z))) (Schedule m z zero))))
.

Definition WeightLaw : Prop :=
allN (fun m => eachPay (fun f =>
  implies (Scope m f) (eqN (Tally m f) (Weighted m f))))
.

Definition StatsLaw : Prop :=
SameStats four five Blue Gold
.

Definition TableLaw : Prop :=
eachMark (fun s =>
  both (eqB (Accepts (Ways four one) five (Rivals four one Blue) s) (Accepts four five Blue s))
        (eqB (Accepts (Ways four one) five (Rivals four one Gold) s) (Accepts four five Gold s)))
.

Definition DifferenceLaw : Prop :=
eachMark (fun s =>
  both (eqB (ApartBit (Accepts four five Blue s) (Accepts four five Gold s)) (BlueOnly s))
        (eqB (ApartBit (Accepts four five Gold s) (Accepts four five Blue s)) (GoldOnly s)))
.

Definition ChangeLaw : Prop :=
allMap (fun r =>
  implies (Order six r)
    (both (iffP (both (Survives four one five Blue r) (deny (Survives four one five Gold r)))
             (eqB (BlueOnly (Early r)) lit))
          (iffP (both (Survives four one five Gold r) (deny (Survives four one five Blue r)))
             (eqB (GoldOnly (Early r)) lit))))
.

Definition TotalsLaw : Prop :=
both (eqN (Fact six) (times six (Fact five)))
    (both (eqN (Tally five (Wins Blue)) Gross) (eqN (Tally five (Wins Gold)) Gross))
.

Definition JointLaw : Prop :=
both (eqN (Tally five (Joint lit lit)) (minus Gross Net))
    (both (eqN (Tally five (Joint lit off)) Net)
      (both (eqN (Tally five (Joint off lit)) Net)
        (eqN (Tally five (Joint off off)) Gross)))
.

Definition StrataLaw : Prop :=
allN (fun b =>
  implies (ltN b six)
    (eqN (Tally five (At b (Wins Blue))) (Tally five (At b (Wins Gold)))))
.

Theorem inside_law : InsideLaw.
Proof.
  intros m s u. unfold iffP,eqB,lit,FitsInside,andB,notB,Sub.
  rewrite Bool.negb_true_iff,DecisionTime.not_exists. split.
  - intros h j l on. specialize (h j l). unfold eqB,lit in on.
    rewrite on in h. apply Bool.negb_false_iff. exact h.
  - intros h j l. destruct (s j) eqn:x;[|reflexivity].
    specialize (h j l x). unfold eqB,lit in h. rewrite h. reflexivity.
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  intros n m g s. unfold iffP,eqB,lit,Accepts. rewrite DecisionTime.any_ok.
  split;intros [j [l x]];exists j;split;try assumption;apply inside_law;assumption.
Qed.

Lemma solo t k m d b (l:b<Ways t k) :
    Alone t k (S m) (Bill d) FirstOnly 0 (Trim t k (Bill d) 0 b).
Proof.
  assert (e:forall x,Trim t k (Bill d) 0 b x=card t k b x).
  { intro x. unfold Trim,andB. apply Bool.andb_true_r. }
  assert (z:forall n,size n (Trim t k (Bill d) 0 b)=size n (card t k b)).
  { induction n as [|n ih];[reflexivity|cbn [size];now rewrite ih,e]. }
  split.
  - rewrite z. unfold leN. rewrite (size_law t k b l). apply Nat.le_min_r.
  - split;[intros x hx on;reflexivity|]. intros j _ ne _. apply Nat.eqb_neq. exact (not_eq_sym ne).
Qed.

Theorem decision_law : DecisionLaw.
Proof.
  intros t k m d r ord.
  pose proof (iff_trans (DecisionTime.receipt_law t k (S m) (Bill d) r FirstOnly ord)
    (compact_law _ _ _ _ _ _)) as go.
  pose proof (witness_law (Ways t k) m (Rivals t k d) (Early r)) as test.
  split.
  - intro ok. destruct (proj2 (proj1 go ok) 0 (Nat.lt_0_succ _) eq_refl) as [b [l [_ early]]].
    apply (proj2 test). exists b. split;[exact l|]. intros j hj on.
    apply Nat.ltb_lt. exact (early (S j) (proj1 (Nat.succ_lt_mono _ _) hj)
      ltac:(unfold neN;lia) (proj1 (read_law _ _ _ _) on)).
  - intro ok. destruct (proj1 test ok) as [b [l all]]. apply (proj2 go). split.
    + intros a _ _. exists 0. split;[apply Nat.lt_0_succ|]. split;[reflexivity|].
      intros x hx on. reflexivity.
    + intros i _ on. apply Nat.eqb_eq in on. change (i=0) in on. subst i.
      exists b. split;[exact l|]. split;[apply solo;assumption|].
      intros [|j] lj ne yes;[exfalso;apply ne;reflexivity|].
      apply Nat.ltb_lt. exact (all j (proj2 (Nat.succ_lt_mono _ _) lj) (proj2 (read_law _ _ _ _) yes)).
Qed.

Theorem probe_law : ProbeLaw.
Proof.
  intros m s. split;[apply AllPairs.order_law|]. intros j lj.
  pose proof (AllPairs.probe_law (S m) FirstOnly 0 (fun x => s (minus x one)) (S j)
    (Nat.lt_0_succ _) (proj1 (Nat.succ_lt_mono _ _) lj) ltac:(unfold neN;lia)) as test.
  change (ltN (TryFirst m s (S j)) (TryFirst m s 0) <-> (false=false /\ s (S j-1)=true)) in test.
  replace (S j-1) with j in test by lia.
  unfold Early,lower,eqB,zero,successor.
  destruct (s j) eqn:w.
  - apply Nat.ltb_lt, test. split;reflexivity.
  - apply Nat.ltb_ge,Nat.nlt_ge. intro lt. destruct (proj1 test lt). discriminate.
Qed.

Lemma stable n m s u g (eq:forall j,j<m -> s j=u j) (yes:Accepts n m g s=true) : Accepts n m g u=true.
Proof.
  destruct (proj1 (witness_law _ _ _ _) yes) as [b [l h]].
  apply (proj2 (witness_law _ _ _ _)). exists b. split;[exact l|].
  intros j hj on. rewrite <- (eq j hj). exact (h j hj on).
Qed.

Theorem sample_law : SampleLaw.
Proof.
  intros t k m d s. destruct (probe_law m s) as [ord agree].
  refine (iff_trans (decision_law _ _ _ _ _ ord) _).
  split;[apply stable;exact agree|apply stable;intros j hj;exact (eq_sym (agree j hj))].
Qed.

Theorem break_law : BreakLaw.
Proof.
  intros m t k d h l e b hb. split.
  - apply (proj2 (sample_law _ _ _ _ _)),(proj2 (witness_law _ _ _ _)).
    exists b. split;[exact hb|intros j hj y;exact y].
  - pose proof (sample_law h l m e (Rivals t k d b)) as eq. split.
    + intro no. destruct (Accepts (Ways h l) m (Rivals h l e) (Rivals t k d b)) eqn:z;
        [exfalso;exact (no (proj2 eq z))|reflexivity].
    + intros z yes. pose proof (proj1 eq yes) as v. unfold eqB,lit,off in *. congruence.
Qed.

Theorem bridge_law : BridgeLaw.
Proof.
  intros m t k d h l e. split.
  - intros keeps b hb. apply (proj1 (sample_law _ _ _ _ _)).
    exact (keeps _ (proj1 (probe_law m _)) (proj1 (break_law m t k d h l e b hb))).
  - intros tests r ord old.
    destruct (proj1 (witness_law _ _ _ _) (proj1 (decision_law _ _ _ _ _ ord) old)) as [b [hb sub]].
    destruct (proj1 (witness_law _ _ _ _) (tests b hb)) as [j [hj inside]].
    apply (proj2 (decision_law _ _ _ _ _ ord)),(proj2 (witness_law _ _ _ _)).
    exists j. split;[exact hj|]. intros i hi y. exact (sub _ hi (inside _ hi y)).
Qed.

Theorem map_law : MapLaw.
Proof.
  intros m n g q c. split.
  - intro tests. apply (LineItems.finite_choices n (fun i j => j<q /\ Sub m (c j) (g i))).
    intros b hb. exact (proj1 (witness_law _ _ _ _) (tests b hb)).
  - intros [w h] b hb. apply (proj2 (witness_law _ _ _ _)). exists (w b). exact (h b hb).
Qed.

Theorem orders_law : OrdersLaw.
Proof.
  intro m. apply OmissionClock.count_law. split;[intros i l|intros i j l u];apply Nat.le_refl.
Qed.

Theorem schedule_law : ScheduleLaw.
Proof.
  intro m. destruct (orders_law m) as [all every]. split.
  - intros z l. exact (proj1 (all z l)).
  - intros r ord. apply every. split;[exact ord|]. split.
    + intros i j v u. inversion u.
    + intros i v j u. inversion u.
Qed.

Lemma width n : Width zero Blank n=S n.
Proof. unfold Width,Blank,zero,successor,minus,addN. f_equal. lia. Qed.

Theorem factor_law : FactorLaw.
Proof.
  intro n. unfold Fact,successor,eqN. rewrite (OmissionClock.factor_law zero n Blank),width. reflexivity.
Qed.

Lemma fact_succ n : Fact (S n)=Fact n*(S n).
Proof. exact (factor_law n). Qed.

Lemma sched m z :
    Schedule (S m) z=Insert (S m) (z mod (S (S m))) (Schedule m (z/(S (S m)))).
Proof.
  unfold Schedule,successor. rewrite unroll,width. reflexivity.
Qed.

Lemma position m p r : Insert (S m) p r 0=if r 0<?p then r 0 else S (r 0).
Proof. reflexivity. Qed.

Lemma placed m p r : Early (Insert (S m) p r) m=(p<=?r 0).
Proof.
  unfold Early,lower,successor,zero. rewrite position,last_slot.
  destruct (r 0<?p) eqn:e;destruct (p<=?r 0) eqn:u;
    apply Nat.ltb_lt in e || apply Nat.ltb_ge in e;
    apply Nat.leb_le in u || apply Nat.leb_gt in u;
    apply Nat.ltb_lt || apply Nat.ltb_ge;lia.
Qed.

Lemma past m p r j (hj:j<m) :
    Early (Insert (S m) p r) j=Early r j.
Proof.
  unfold Early,lower,successor,zero.
  rewrite (shift (S j) (S m) p r ltac:(lia)),(shift 0 (S m) p r ltac:(lia)).
  destruct (r (S j)<?r 0) eqn:e.
  - apply Nat.ltb_lt. apply rising. apply Nat.ltb_lt. exact e.
  - apply Nat.ltb_ge. apply Nat.ltb_ge in e.
    destruct (Nat.eq_dec (r 0) (r (S j))) as [eq|ne].
    + rewrite eq. reflexivity.
    + apply Nat.lt_le_incl,rising. lia.
Qed.

Lemma size_ext m s u (e:forall i,i<m -> s i=u i) : size m s=size m u.
Proof. induction m as [|m ih];[reflexivity|]. cbn [size]. rewrite e,ih;[reflexivity|intros;apply e;lia|lia]. Qed.

Theorem time_law : TimeLaw.
Proof.
  unfold TimeLaw,allN,implies,ltN,eqN,zero,successor.
  intro m. induction m as [|m ih];intros z l.
  - change (z<1) in l. replace z with 0 by lia. reflexivity.
  - rewrite fact_succ in l.
    specialize (ih (z/S (S m)) ltac:(apply Nat.Div0.div_lt_upper_bound;nia)).
    rewrite sched,position. cbn [size].
    rewrite placed,(size_ext m _ _ (past m (z mod S (S m)) (Schedule m (z/S (S m))))),ih.
    destruct (z mod S (S m) <=? Schedule m (z/S (S m)) 0) eqn:e;
      destruct (Schedule m (z/S (S m)) 0 <? z mod S (S m)) eqn:u;
      apply Nat.leb_le in e || apply Nat.leb_gt in e;
      apply Nat.ltb_lt in u || apply Nat.ltb_ge in u;lia.
Qed.

Lemma sum_same n a b (e:forall i,i<n -> a i=b i) : sumN n a=sumN n b.
Proof. induction n as [|n ih];[reflexivity|]. cbn [sumN]. rewrite e,ih;[reflexivity|intros;apply e;lia|lia]. Qed.

Lemma joined n k a : sumN (n+k) a=sumN n a+sumN k (fun j => a (n+j)).
Proof.
  induction k as [|k ih];[rewrite Nat.add_0_r;cbn [sumN];lia|].
  rewrite Nat.add_succ_r. cbn [sumN]. rewrite ih. lia.
Qed.

Lemma grouped n k a : sumN (n*k) a=sumN n (fun i => sumN k (fun j => a (i*k+j))).
Proof.
  induction n as [|n ih];[reflexivity|]. rewrite Nat.mul_succ_l,joined,ih. reflexivity.
Qed.

Lemma fixed_sum n a : sumN n (fun _ => a)=n*a.
Proof. induction n as [|n ih];[reflexivity|]. cbn [sumN]. rewrite ih. nia. Qed.

Lemma two_costs m q a b g (l:q<=m)
    (prior:forall i,i<q -> g i=a) (after:forall i,q<=i -> i<m -> g i=b) :
    sumN m g=q*a+(m-q)*b.
Proof.
  pose proof (sum_same q g (fun _ => a) prior) as first.
  pose proof (sum_same (m-q) (fun i => g (q+i)) (fun _ => b)
    (fun i hi => after (q+i) ltac:(lia) ltac:(lia))) as last.
  pose proof (joined q (m-q) g) as e.
  replace (q+(m-q)) with m in e by lia. now rewrite first,last,!fixed_sum in e.
Qed.

Definition setOne (s:Mark) m b : Mark := fun j => if Nat.eq_dec j m then b else s j.
Definition liftPay m (f:Pay) : Pay :=
  fun s => (S (size m s))*f (setOne s m true)+(S (m-size m s))*f (setOne s m false).

Lemma insert_pay m p r f (dep:Scope (S m) f) :
    f (Early (Insert (S m) p r))=f (setOne (Early r) m (p<=?r 0)).
Proof.
  apply dep. intros j l. unfold setOne. destruct (Nat.eq_dec j m) as [e|ne].
  - subst j. apply placed.
  - apply past. unfold ltN in l. lia.
Qed.

Lemma sum_lift m f (dep:Scope (S m) f) : Tally (S m) f=Tally m (liftPay m f).
Proof.
  unfold Tally,successor. rewrite fact_succ,grouped.
  apply sum_same. intros z hz.
  pose proof (time_law m z hz) as time.
  assert (bound:Schedule m z 0<S m).
  { exact (proj1 (proj1 (proj1 (orders_law m) z hz)) 0 (Nat.lt_0_succ _)). }
  assert (key:forall j,j<S (S m) ->
      f (Early (Schedule (S m) (z*S (S m)+j)))=
      f (setOne (Early (Schedule m z)) m (j<=?Schedule m z 0))).
  { intros j hj. rewrite sched,Nat.div_add_l by lia.
    replace ((z * S (S m) + j) mod S (S m)) with j.
    - rewrite Nat.div_small by lia. rewrite Nat.add_0_r. apply insert_pay. assumption.
    - rewrite Nat.add_comm,Nat.Div0.mod_add,Nat.mod_small by lia. reflexivity. }
  unfold liftPay. rewrite time. unfold zero.
  replace (S (m-Schedule m z 0)) with (S (S m)-S (Schedule m z 0)) by lia.
  apply two_costs;[lia| |].
  - intros i hi. rewrite key,(proj2 (Nat.leb_le i (Schedule m z 0)) ltac:(lia)) by lia. reflexivity.
  - intros i hi u. rewrite key,(proj2 (Nat.leb_gt i (Schedule m z 0)) ltac:(lia)) by lia. reflexivity.
Qed.

Lemma lifted m f (scope:Scope (S m) f) : Scope m (liftPay m f).
Proof.
  intros s u e. assert (v:forall b,f (setOne s m b)=f (setOne u m b)).
  { intro b. apply scope. intros j hj. unfold setOne. destruct (Nat.eq_dec j m);
    [reflexivity|apply e;unfold ltN in *;lia]. }
  unfold liftPay,eqN. rewrite (size_ext m s u e),!v. reflexivity.
Qed.

Lemma split_same m f g (eq:forall s,f s=g s) : splitPay m f=splitPay m g.
Proof.
  revert f g eq. induction m as [|m ih];intros f g eq.
  - apply eq.
  - cbn [splitPay]. apply ih. intro s. rewrite !eq. reflexivity.
Qed.

Lemma weight_step m f : Weighted m (liftPay m f)=Weighted (S m) f.
Proof.
  unfold Weighted. cbn [splitPay]. apply split_same. intro s.
  assert (e:forall b,size m (setOne s m b)=size m s).
  { intro b. apply size_ext. intros i hi. unfold setOne. destruct (Nat.eq_dec i m);[lia|reflexivity]. }
  assert (t:size (S m) (setOne s m true)=S (size m s)).
  { cbn [size]. rewrite e. unfold setOne. destruct (Nat.eq_dec m m);lia. }
  assert (u:size (S m) (setOne s m false)=size m s).
  { cbn [size]. rewrite e. unfold setOne. destruct (Nat.eq_dec m m);lia. }
  change (Weight m s * liftPay m f s=
    Weight (S m) (setOne s m false)*f (setOne s m false)+
    Weight (S m) (setOne s m true)*f (setOne s m true)).
  unfold Weight,liftPay,minus,times. rewrite t,u,Nat.sub_succ.
  replace (S m-size m s) with (S (m-size m s)) by (pose proof (count_bound s m);lia).
  rewrite !fact_succ. nia.
Qed.

Theorem weight_law : WeightLaw.
Proof.
  intro m. induction m as [|m ih];intros f scope.
  - change (0+f (Early (Schedule 0 0))=1*f (fun _ => false)).
    rewrite Nat.add_0_l,Nat.mul_1_l. apply scope. intros j l. inversion l.
  - exact (eq_trans (sum_lift _ _ scope) (eq_trans (ih _ (lifted _ _ scope)) (weight_step _ _))).
Qed.

Theorem stats_law : StatsLaw.
Proof.
  split.
  - intros [|[|[|[|[|j]]]]] l;try reflexivity;unfold ltN,five in l;lia.
  - intros a b hl hu. unfold ltN,four in hl,hu.
    destruct a as [|[|[|[|a]]]];destruct b as [|[|[|[|b]]]];try lia;reflexivity.
Qed.

Lemma change_grid n m g c s (e:forall i,i<n -> forall j,j<m -> g i j=c i j) :
    Accepts n m g s=Accepts n m c s.
Proof.
  assert (a:Accepts n m g s=true <-> Accepts n m c s=true).
  { refine (iff_trans (witness_law _ _ _ _) (iff_trans _ (iff_sym (witness_law _ _ _ _)))).
    split;intros [b [hb p]];exists b;split;try assumption;intros j hj y.
    - exact (p j hj (eq_trans (e _ hb _ hj) y)).
    - exact (p j hj (eq_trans (eq_sym (e _ hb _ hj)) y)). }
  destruct (Accepts n m g s),(Accepts n m c s);intuition congruence.
Qed.

Theorem table_law : TableLaw.
Proof.
  intro s. split.
  - change (Accepts 4 5 (Rivals four one Blue) s=Accepts 4 5 Blue s).
    apply change_grid. intros [|[|[|[|j]]]] l;try lia;intros [|[|[|[|[|q]]]]] h;try lia;reflexivity.
  - change (Accepts 4 5 (Rivals four one Gold) s=Accepts 4 5 Gold s).
    apply change_grid. intros [|[|[|[|j]]]] l;try lia;intros [|[|[|[|[|q]]]]] h;try lia;reflexivity.
Qed.

Lemma local_read n m s u g (e:forall j,j<m -> s j=u j) :
    Accepts n m g s=Accepts n m g u.
Proof.
  assert (eq:Accepts n m g s=true <-> Accepts n m g u=true)
    by (split;apply stable;[exact e|intros j l;exact (eq_sym (e j l))]).
  destruct (Accepts n m g s),(Accepts n m g u);intuition congruence.
Qed.

Definition five_bits (a b c d e:bool) : Mark :=
  fun i => match i with 0 => a | 1 => b | 2 => c | 3 => d | _ => e end.

Lemma gap a b c d e :
    let s:=five_bits a b c d e in
    ApartBit (Accepts 4 5 Blue s) (Accepts 4 5 Gold s)=BlueOnly s /\
    ApartBit (Accepts 4 5 Gold s) (Accepts 4 5 Blue s)=GoldOnly s.
Proof. destruct a,b,c,d,e;split;reflexivity. Qed.

Theorem difference_law : DifferenceLaw.
Proof.
  intro s. pose (v:=five_bits (s 0) (s 1) (s 2) (s 3) (s 4)).
  assert (e:forall j,j<5 -> s j=v j) by (intros [|[|[|[|[|j]]]]] l;try reflexivity;lia).
  rewrite (local_read four five s v Blue e),(local_read four five s v Gold e).
  exact (gap (s 0) (s 1) (s 2) (s 3) (s 4)).
Qed.

Lemma gap_bit (p q:Prop) (a b:bool) (x:p <-> a=true) (y:q <-> b=true) :
    p /\ ~q <-> ApartBit a b=true.
Proof. rewrite x,y. destruct a,b;unfold ApartBit,andB,notB;cbn;intuition congruence. Qed.

Theorem change_law : ChangeLaw.
Proof.
  intros r ord. pose proof (decision_law four one five Blue r ord) as a.
  pose proof (decision_law four one five Gold r ord) as b.
  destruct (table_law (Early r)) as [x y]. destruct (difference_law (Early r)) as [p q].
  unfold eqB in x,y,a,b,p,q. rewrite x in a. rewrite y in b.
  rewrite <- p,<- q. split;[exact (gap_bit _ _ _ _ a b)|exact (gap_bit _ _ _ _ b a)].
Qed.

Lemma wins_local d : Scope five (Wins d).
Proof. intros s u e. unfold Wins. rewrite (local_read four five s u d e). reflexivity. Qed.

Lemma joint_local x y : Scope five (Joint x y).
Proof.
  intros s u e. unfold Joint.
  rewrite (local_read four five s u Blue e),(local_read four five s u Gold e). reflexivity.
Qed.

Lemma at_local b d : Scope five (At b (Wins d)).
Proof.
  intros s u e. unfold At. rewrite (size_ext five s u e),(wins_local d s u e). reflexivity.
Qed.

Theorem totals_law : TotalsLaw.
Proof.
  split;[reflexivity|]. split.
  - refine (eq_trans (weight_law _ _ (wins_local Blue)) _). vm_compute. reflexivity.
  - refine (eq_trans (weight_law _ _ (wins_local Gold)) _). vm_compute. reflexivity.
Qed.

Theorem joint_law : JointLaw.
Proof.
  split;[|split;[|split]].
  - refine (eq_trans (weight_law _ _ (joint_local lit lit)) _). vm_compute. reflexivity.
  - refine (eq_trans (weight_law _ _ (joint_local lit off)) _). vm_compute. reflexivity.
  - refine (eq_trans (weight_law _ _ (joint_local off lit)) _). vm_compute. reflexivity.
  - refine (eq_trans (weight_law _ _ (joint_local off off)) _). vm_compute. reflexivity.
Qed.

Theorem strata_law : StrataLaw.
Proof.
  intros b l.
  refine (eq_trans (weight_law _ _ (at_local b Blue))
    (eq_trans _ (eq_sym (weight_law _ _ (at_local b Gold))))).
  destruct b as [|[|[|[|[|[|b]]]]]];[ | | | | | |unfold ltN,six in l;lia];vm_compute;reflexivity.
Qed.

From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables.

Definition hits (r:Row) (x:nat) := count_occ Nat.eq_dec r x.
Definition below (r:Row) (x:nat) := high (filter (fun z=>z<?x) r).
Fixpoint divisor (r:Row) : nat :=
  match r with []=>0 | x::s=>Nat.gcd x (divisor s) end.
Definition divides (n m:nat) := Nat.divide n m.
Definition allRules (p:(nat -> nat -> nat) -> Prop) := forall f,p f.
Definition eleven := 11.
Definition sixteen := 16.
Definition mapN (f:View) (r:Row) := map f r.
Definition eqR (r s:Row) := r=s.

Definition Weight : nat -> nat -> nat -> nat :=
fun m a i => times m (times (successor i) (minus a i))
.

Definition Span : nat -> nat -> nat :=
fun c p => minus (addN c (addN c p)) one
.

Definition Crown : nat -> nat -> nat -> nat :=
fun m c p => times m (times c (addN c p))
.

Definition Step : nat -> nat -> nat :=
fun m p => times m (successor p)
.

Definition Shelf : nat -> nat -> nat -> nat :=
fun m c p => minus (Crown m c p) (Step m p)
.

Definition Admits : nat -> Row -> Row -> Prop :=
fun m s v => both (RangeOK lit m s)
  (both (ltN zero (total s)) (sameBag v (Sheet lit m s)))
.

Definition Bounded : Row -> nat -> nat -> Prop :=
fun v h j => allN (fun z => implies (has z v)
  (either (eqN z h) (leN z j)))
.

Definition Ridge : Row -> nat -> nat -> Prop :=
fun v h j => both (eqN (high v) h) (eqN (below v (high v)) j)
.

Definition LowPair : Row -> nat -> Prop :=
fun v m => Ridge v (times m two) zero
.

Definition Tall : Row -> nat -> Prop :=
fun v m => both (ltN (times m three) (high v))
  (both (eqN (minus (high v) (below v (high v))) m)
    (eqN (hits v (below v (high v))) (times two (hits v (high v)))))
.

Definition Wide : Row -> nat -> Prop :=
fun v m => both (leN (times m six) (high v))
  (both (eqN (minus (high v) (below v (high v))) (times m two))
    (either (eqN (hits v (below v (high v))) (hits v (high v)))
      (both (eqN (high v) (times m six)) (has (times m three) v))))
.

Definition Twin : Row -> bool :=
fun v => sameN (hits v (high v)) (hits v (below v (high v)))
.

Definition Formula : nat -> nat -> bool -> nat :=
fun h j b => choose (orB b (atLeast (times three (minus h j)) h))
    (ratio (minus h j) two) (minus h j)
.

Definition ReadScale : Row -> nat :=
fun v => Formula (high v) (below v (high v)) (Twin v)
.

Definition GridRead : Row -> nat :=
fun v => choose (orB (sameN (high v) (divisor v))
  (sameN (hits v (high v)) (hits v (minus (high v) (divisor v)))))
    (ratio (divisor v) two) (divisor v)
.

Definition Factors : Row -> Row :=
fun v => Decode lit (ReadScale v) v
.

Definition Partner : nat -> Row :=
fun m => chooseRow (sameN m one) blank (push m blank)
.

Definition Origin : Row -> Row -> Row -> Prop :=
fun r s v => both (Valid r s) (sameBag v (Sheet lit (timesAll r) s))
.

Definition Works : Row -> Prop :=
fun v => someRow (fun r => someRow (fun s => Origin r s v))
.

Definition Confirm : Row -> bool :=
fun v => andB (atLeast (ReadScale v) one)
  (andB (longEnough (Factors v))
    (andB (andB (atLeast (total (Factors v)) three) (oddN (total (Factors v))))
      (bagTest v (Sheet lit (ReadScale v) (Factors v)))))
.

Definition Copper : Row :=
push two (push two (push two (push eleven (push eleven blank))))
.

Definition Olive : Row :=
push six (push six (push sixteen blank))
.

Definition LeftMail : Row :=
Sheet lit two Copper
.

Definition RightMail : Row :=
Sheet lit one Olive
.

Definition SameWindow : Row -> Row -> Prop :=
fun u v => both (eqN (total u) (total v)) (both (eqN (high u) (high v))
  (both (eqN (below u (high u)) (below v (high v)))
    (eqN (hits u (high u)) (hits v (high v)))))
.

Definition Quote : Row -> nat :=
fun v => Drawers (Partner (ReadScale v)) (Factors v)
.

Definition Serves : Row -> nat -> Prop :=
fun v n => allRows (fun r => allRows (fun s =>
    implies (Origin r s v) (leN (Drawers r s) n)))
.

Definition Fourteen : Row :=
push (times two four) blank
.

Definition ThirdMail : Row :=
Sheet lit (times two four) Wings
.

Definition Multiply : nat -> Row -> Row :=
fun k v => mapN (fun x => times k x) v
.

Definition ValueLaw : Prop :=
allN (fun m => allN (fun a => allN (fun x =>
  iffP (has x (Strip lit m a)) (someN (fun i => both (ltN i a) (eqN x (Weight m a i)))))))
.

Definition UnitLaw : Prop :=
allN (fun m => allN (fun c => allN (fun p => allN (fun i =>
  implies (ltN zero m) (implies (leN two c) (implies (leN p one)
   (implies (ltN i (Span c p))
     (both (iffP (eqN (Weight m (Span c p) i) (Crown m c p))
       (either (eqN (successor i) c) (eqN (successor i) (addN c p))))
       (iffP (eqN (Weight m (Span c p) i) (Shelf m c p))
         (either (eqN (addN i two) c) (eqN i (addN c p))))))))))))
.

Definition BlockLaw : Prop :=
allN (fun m => allN (fun c => allN (fun p =>
  implies (ltN zero m) (implies (leN two c) (implies (leN p one)
    (both (Bounded (Strip lit m (Span c p)) (Crown m c p) (Shelf m c p))
      (both (eqN (hits (Strip lit m (Span c p)) (Crown m c p)) (successor p))
        (eqN (hits (Strip lit m (Span c p)) (Shelf m c p)) two))))))))
.

Definition ShortLaw : Prop :=
allN (fun m => allN (fun c => allN (fun p => allN (fun b => allN (fun x =>
  implies (ltN zero m) (implies (leN two c) (implies (leN p one)
    (implies (ltN b (Span c p)) (implies (has x (Strip lit m b))
      (both (leN x (Shelf m c p)) (implies (eqN x (Shelf m c p))
        (both (eqN c two) (both (eqN p one) (eqN b three))))))))))))))
.

Definition PeakLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v => allN (fun c => allN (fun p =>
  implies (Admits m s v) (implies (leN two c) (implies (leN p one)
    (implies (eqN (high s) (Span c p))
      (both (Ridge v (Crown m c p) (Shelf m c p))
        (both (eqN (hits v (Crown m c p)) (times (successor p) (hits s (Span c p))))
         (leN (times two (hits s (Span c p))) (hits v (Shelf m c p)))))))))))))
.

Definition FlatLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v =>
  implies (Admits m s v) (implies (eqN (high s) two) (LowPair v m)))))
.

Definition ProfileLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v =>
  implies (Admits m s v) (either (LowPair v m) (either (Tall v m) (Wide v m))))))
.

Definition BitLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v =>
  implies (Admits m s v) (eqN (ReadScale v) m))))
.

Definition WindowLaw : Prop :=
both (Origin (push two blank) Copper LeftMail) (both (Origin blank Olive RightMail)
  (both (eqN (Drawers (push two blank) Copper) (Drawers blank Olive))
    (both (SameWindow LeftMail RightMail) (deny (eqB (Twin LeftMail) (Twin RightMail))))))
.

Definition NeedLaw : Prop :=
allRules (fun f =>
  deny (allRows (fun r => allRows (fun s => allRows (fun v =>
    implies (Origin r s v) (eqN (f (high v) (below v (high v))) (timesAll r)))))))
.

Definition DivisorLaw : Prop :=
allRows (fun v => allN (fun x =>
  iffP (divides x (divisor v)) (allN (fun z => implies (has z v) (divides x z)))))
.

Definition GridLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v =>
  implies (Admits m s v) (either (eqN (divisor v) m) (eqN (divisor v) (times m two))))))
.

Definition SecondLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v =>
  implies (Admits m s v) (eqN (GridRead v) m))))
.

Definition CrossLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun u => allRows (fun v =>
  implies (Explains r s u v) (both (eqN (MinimumCount u) (ReadScale v))
  (eqN (MinimumCount u) (GridRead v)))))))
.

Definition PeelingLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v =>
  implies (Admits m s v) (sameBag (Factors v) s))))
.

Definition NecessityLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v =>
  implies (Origin r s v) (both (eqN (timesAll r) (ReadScale v))
    (sameBag s (Factors v))))))
.

Definition CompletionLaw : Prop :=
allRows (fun v =>
  implies (Works v) (Origin (Partner (ReadScale v)) (Factors v) v))
.

Definition ChoicesLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v =>
  iffP (Origin r s v)
   (both (Works v) (both (Valid r s)
     (both (eqN (timesAll r) (ReadScale v)) (sameBag s (Factors v))))))))
.

Definition DecisionLaw : Prop :=
allRows (fun v =>
  iffP (eqB (Confirm v) lit) (Works v))
.

Definition NoLaw : Prop :=
allRows (fun v =>
  iffP (eqB (Confirm v) off) (deny (Works v)))
.

Definition ProductLaw : Prop :=
allRows (fun r =>
  implies (allN (fun a => implies (has a r) (leN two a)))
   (both (leN (minus (mass r) (total r)) (minus (timesAll r) one))
     (iffP (eqN (minus (mass r) (total r)) (minus (timesAll r) one))
       (leN (total r) one))))
.

Definition FloorLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v =>
  implies (Origin r s v)
    (both (leN (Drawers r s) (Quote v))
      (iffP (eqN (Drawers r s) (Quote v)) (leN (total r) one))))))
.

Definition BudgetLaw : Prop :=
allRows (fun v => allN (fun n =>
  implies (Works v) (iffP (Serves v n) (leN (Quote v) n))))
.

Definition ThreeLaw : Prop :=
both (Origin Wings Wings ThirdMail)
    (both (Origin (push two (push four blank)) Wings ThirdMail)
      (both (Origin Fourteen Wings ThirdMail)
        (both (ltN (Drawers Wings Wings) seventeen)
          (both (eqN (Drawers (push two (push four blank)) Wings) seventeen)
            (ltN seventeen (Drawers Fourteen Wings))))))
.

Definition ExposeLaw : Prop :=
allRows (fun u => allRows (fun v =>
  implies (Possible u v) (both (eqN (MinimumCount u) (ReadScale v))
    (eqN (MinimumCount u) (GridRead v)))))
.

Definition MapLaw : Prop :=
allN (fun k => allN (fun m => allRows (fun s =>
  eqR (Multiply k (Sheet lit m s)) (Sheet lit (times k m) s))))
.

Definition AmplifyLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v => allN (fun k =>
  implies (Origin r s v) (implies (ltN zero k)
    (Origin (Partner (times k (timesAll r))) s (Multiply k v)))))))
.

Definition MultiplyLaw : Prop :=
allRows (fun v => allN (fun k =>
  implies (Works v) (implies (ltN zero k) (both (Works (Multiply k v))
    (both (eqN (ReadScale (Multiply k v)) (times k (ReadScale v)))
       (sameBag (Factors (Multiply k v)) (Factors v)))))))
.

Definition DetachedLaw : Prop :=
allRows (fun u => allRows (fun v => allN (fun k =>
  implies (Possible u v) (implies (ltN one k) (deny (Possible u (Multiply k v)))))))
.



Lemma weight_at m a i : AtIndex true m a i=[Weight m a i].
Proof. reflexivity. Qed.

Theorem value_law : ValueLaw.
Proof.
  intros m a x. change (In x (flat_map (AtIndex true m a) (seq 0 a)) <->
    exists i, i<a /\ x=Weight m a i).
  rewrite in_flat_map. split;intros [i [p q]];exists i.
  - rewrite in_seq in p. rewrite weight_at in q. destruct q as [e|[]]. split;lia.
  - split;[apply in_seq;lia|rewrite weight_at;left;symmetry;exact q].
Qed.

Lemma distance_id c p j (hp:p<=1) (h:j<=c+c+p) :
    exists w, j*(c+c+p-j)+w*(w+p)=c*(c+p) /\ (j+w=c \/ c+p+w=j).
Proof.
  destruct (Nat.le_gt_cases j c);[exists (c-j)|exists (j-(c+p))];split;nia.
Qed.

Lemma slot c p m i (hm:0<m) (hc:2<=c) (hp:p<=1) (hi:i<Span c p) :
    (Weight m (Span c p) i=Crown m c p <-> i+1=c \/ i+1=c+p) /\
    (Weight m (Span c p) i=Shelf m c p <-> i+2=c \/ i=c+p) /\
    (Weight m (Span c p) i=Crown m c p \/ Weight m (Span c p) i<=Shelf m c p).
Proof.
  unfold Weight,Span,Shelf,Crown,Step,minus,one,addN,successor,times in *.
  destruct (distance_id c p (i+1) hp ltac:(lia)) as [w [e t]].
  replace (c+(c+p)-1-i) with (c+c+p-(i+1)) by lia.
  assert (g:m*((i+1)*(c+c+p-(i+1)))+m*(w*(w+p))=m*(c*(c+p)))
    by (rewrite <- Nat.mul_add_distr_l,e;reflexivity).
  rewrite <- (Nat.add_1_r i), <- (Nat.add_1_r p).
  assert (r:0<m*(p+1)) by nia.
  assert (q:0<m*(c*(c+p))) by (apply Nat.mul_pos_pos;nia).
  clear e hi. remember (m*((i+1)*(c+c+p-(i+1)))) as value in *. clear Heqvalue.
  remember (m*(c*(c+p))) as cap in *. clear Heqcap.
  destruct (Nat.eq_dec w 0) as [z|z].
  - subst w. rewrite Nat.mul_0_l,Nat.mul_0_r in g.
    assert (t0:i+1=c \/ i+1=c+p) by lia. split;[split;[auto|intros;lia]|split;[split;intros;lia|left;lia]].
  - destruct (Nat.eq_dec w 1) as [u|u].
    + subst w. rewrite Nat.mul_1_l,(Nat.add_comm 1) in g. assert (t1:i+2=c \/ i=c+p) by lia.
      split;[split;intros;lia|split;[split;[auto|intros;lia]|right;lia]].
    + assert (b:p+1<w*(w+p)) by nia.
      assert (b2:m*(p+1)<m*(w*(w+p))) by (apply Nat.mul_lt_mono_pos_l;lia).
      split;[split;intros;lia|split;[split;intros;lia|right;lia]].
Qed.

Theorem unit_law : UnitLaw.
Proof.
  intros m c p i hm hc hp hi. destruct (slot c p m i hm hc hp hi) as [x [y z]].
  rewrite Nat.add_1_r in x. exact (conj x y).
Qed.

Lemma count_atom (f:nat->Row) x i (s:Row)
    (pred:forall j,In j s -> hits (f j) x=if Nat.eq_dec j i then 1 else 0) :
    hits (flat_map f s) x=hits s i.
Proof.
  unfold hits in *. induction s as [|j t ih];[reflexivity|].
  cbn [flat_map]. rewrite count_occ_app,pred by (left;reflexivity).
  rewrite ih by (intros;apply pred;right;assumption).
  cbn [count_occ]. destruct (Nat.eq_dec j i);lia.
Qed.

Lemma count_pair (f:nat->Row) x i j (s:Row)
    (pred:forall z,In z s -> hits (f z) x=
        (if Nat.eq_dec z i then 1 else 0)+(if Nat.eq_dec z j then 1 else 0)) :
    hits (flat_map f s) x=hits s i+hits s j.
Proof.
  unfold hits in *. induction s as [|z t ih];[reflexivity|].
  cbn [flat_map]. rewrite count_occ_app,pred by (left;reflexivity).
  rewrite ih by (intros;apply pred;right;assumption).
  cbn [count_occ]. destruct (Nat.eq_dec z i),(Nat.eq_dec z j);lia.
Qed.

Lemma one_index i a (h:i<a) : hits (seq 0 a) i=1.
Proof.
  unfold hits. apply (proj1 (NoDup_count_occ' Nat.eq_dec (seq 0 a)) (seq_NoDup _ _)).
  apply in_seq. lia.
Qed.

Lemma exactly m a x i (hi:i<a)
    (p:forall j,j<a -> (Weight m a j=x <-> j=i)) : hits (Strip true m a) x=1.
Proof.
  change (hits (flat_map (AtIndex true m a) (seq 0 a)) x=1).
  rewrite (count_atom _ _ i);[apply one_index,hi|].
  intros j h. rewrite weight_at. apply in_seq in h. specialize (p j ltac:(lia)).
  unfold hits. cbn [count_occ]. destruct (Nat.eq_dec (Weight m a j) x),(Nat.eq_dec j i);lia.
Qed.

Lemma exactly_two m a x i j (hi:i<a) (hj:j<a) (ne:i<>j)
    (p:forall k,k<a -> (Weight m a k=x <-> k=i \/ k=j)) : hits (Strip true m a) x=2.
Proof.
  change (hits (flat_map (AtIndex true m a) (seq 0 a)) x=2).
  rewrite (count_pair _ _ i j);[rewrite !one_index;lia|].
  intros k h. rewrite weight_at. apply in_seq in h. specialize (p k ltac:(lia)).
  unfold hits. cbn [count_occ].
  destruct (Nat.eq_dec (Weight m a k) x),(Nat.eq_dec k i),(Nat.eq_dec k j);lia.
Qed.

Theorem block_law : BlockLaw.
Proof.
  intros m c p hm hc hp. unfold leN,one,two in hc,hp.
  assert (n:Span c p=c+(c+p)-1) by reflexivity.
  split.
  - intros x h. apply value_law in h. destruct h as [i [hi e]].
    unfold eqN in e. subst x. exact (proj2 (proj2 (slot _ _ _ _ hm hc hp hi))).
  - split.
    + destruct (Nat.eq_dec p 0) as [h|h].
      * subst p. apply (exactly m _ _ (c-1));[lia|].
        intros j hj. rewrite (proj1 (slot c 0 m j hm hc hp hj)). lia.
      * assert (p=1) by lia. subst p. apply (exactly_two m _ _ (c-1) c);try lia.
        intros j hj. rewrite (proj1 (slot c 1 m j hm hc hp hj)). lia.
    + apply (exactly_two m _ _ (c-2) (c+p));try lia.
      intros j hj. rewrite (proj1 (proj2 (slot c p m j hm hc hp hj))). lia.
Qed.

Lemma lower_bound b m k p x (hp:p<=1) (hb:b+1<=k+k+p)
    (hx:In x (Strip true m b)) : x<=m*(k*(k+p)).
Proof.
  apply value_law in hx. destruct hx as [i [hi e]].
  unfold ltN in hi. destruct (distance_id k p (i+1) hp ltac:(lia)) as [w [eq _]].
  unfold eqN,Weight,times,successor,minus in e. rewrite e.
  apply Nat.mul_le_mono_l. rewrite <- Nat.add_1_r.
  assert (e1:b-i<=k+k+p-(i+1)) by lia.
  rewrite <- eq. eapply Nat.le_trans;[apply Nat.mul_le_mono_l;exact e1|apply Nat.le_add_r].
Qed.

Theorem short_law : ShortLaw.
Proof.
  intros m c p b x hm hc hp hb hx.
  unfold ltN,zero,leN,Span,addN,minus,one,two in *.
  change (x<=m*(c*(c+p))-m*(S p) /\
    (x=m*(c*(c+p))-m*(S p) -> c=2 /\ p=1 /\ b=3)).
  assert (g:p=0 \/ p=1) by lia. destruct g as [g|g];subst p.
  - pose proof (lower_bound b m (c-1) 1 x ltac:(lia) ltac:(lia) hx) as h.
    replace (c-1+1) with c in h by lia.
    assert (e:(c-1)*c+c=c*c) by nia.
    assert (e1:m*((c-1)*c)+m*c=m*(c*c)) by (rewrite <- Nat.mul_add_distr_l,e;reflexivity).
    assert (e2:m*2<=m*c) by (apply Nat.mul_le_mono_l;lia).
    rewrite Nat.add_0_r. lia.
  - pose proof (lower_bound b m c 0 x ltac:(lia) ltac:(lia) hx) as h.
    rewrite Nat.add_0_r in h. rewrite (Nat.mul_add_distr_l c c 1),Nat.mul_1_r,Nat.mul_add_distr_l.
    assert (e2:m*2<=m*c) by (apply Nat.mul_le_mono_l;lia).
    split;[lia|]. intro eq. assert (c=2).
    { destruct (Nat.eq_dec c 2);[assumption|].
      assert (m*2<m*c) by (apply Nat.mul_lt_mono_pos_l;lia). lia. }
    subst c. destruct (Nat.le_gt_cases b 2).
    + pose proof (lower_bound b m 1 1 x ltac:(lia) ltac:(lia) hx) as lim.
      change (x<=m*2) in lim. lia.
    + lia.
Qed.

Lemma high_iff_local (r:Row) (x:nat) : high r<=x <-> forall z, In z r -> z<=x.
Proof. apply BlindTables.high_iff. Qed.

Lemma high_in (r:Row) (p:0<length r) : In (high r) r.
Proof.
  induction r as [|a t ih];[cbn in p;lia|]. change (In (Nat.max a (high t)) (a::t)).
  destruct (Nat.le_ge_cases a (high t)) as [u|u].
  - rewrite Nat.max_r by lia. destruct t as [|b s].
    + change (a<=0) in u. left. change (a=0). lia.
    + right. apply ih. cbn. lia.
  - rewrite Nat.max_l by lia. left. reflexivity.
Qed.

Lemma upper r x (h:In x r) : x<=high r.
Proof. exact (proj1 (high_iff_local r _) (Nat.le_refl _) x h). Qed.

Lemma hit_yes r x : 0<hits r x <-> In x r.
Proof. symmetry. exact (count_occ_In Nat.eq_dec r x). Qed.

Lemma hit_none r x (p:~In x r) : hits r x=0.
Proof. destruct (Nat.eq_dec (hits r x) 0);[assumption|exfalso;apply p,hit_yes;lia]. Qed.

Lemma identify v h j (x:j<h) (p:Bounded v h j) (a:0<hits v h)
    (b:j=0 \/ 0<hits v j) : Ridge v h j.
Proof.
  assert (top:high v=h).
  { apply Nat.le_antisymm.
    - apply high_iff_local. intros y f. specialize (p y f). unfold either,eqN,leN in p. lia.
    - apply upper,hit_yes,a. }
  split;[exact top|]. rewrite top. unfold below,eqN. apply Nat.le_antisymm.
  - apply high_iff_local. intros y f. apply filter_In in f. destruct f as [hy l].
    apply Nat.ltb_lt in l. specialize (p y hy). unfold either,eqN,leN in p. lia.
  - destruct b as [z|z];[lia|]. apply upper,filter_In.
    split;[apply hit_yes,z|apply Nat.ltb_lt,x].
Qed.

Lemma step_less m c p (hm:0<m) (hc:2<=c) (hp:p<=1) : Step m p<Crown m c p.
Proof.
  unfold Step,Crown,times,successor,addN. apply Nat.mul_lt_mono_pos_l;nia.
Qed.

Lemma hits_app (r s:Row) x : hits (r++s) x=hits r x+hits s x.
Proof. apply count_occ_app. Qed.

Lemma shape m c p (hm:0<m) (hc:2<=c) (hp:p<=1) s (u:forall a,In a s->a<=Span c p) :
    Bounded (Sheet true m s) (Crown m c p) (Shelf m c p) /\
    hits (Sheet true m s) (Crown m c p)=(p+1)*hits s (Span c p) /\
    2*hits s (Span c p)<=hits (Sheet true m s) (Shelf m c p) /\
    (hits (Sheet true m s) (Shelf m c p)=2*hits s (Span c p) \/
      (c=2 /\ p=1 /\ In 3 s)).
Proof.
  induction s as [|a t ih].
  - split;[intros y h;contradiction|]. unfold hits,Sheet,useAll. cbn. lia.
  - destruct (ih (fun b f=>u b (or_intror f))) as [wt [qt [rt st]]].
    pose proof (u a (or_introl eq_refl)) as ub.
    assert (hh:Shelf m c p<Crown m c p).
    { pose proof (step_less m c p hm hc hp). unfold Shelf,minus.
      assert (0<Step m p) by (unfold Step,times,successor;nia). lia. }
    assert (lim:Bounded (Strip true m a) (Crown m c p) (Shelf m c p)).
    { destruct (proj1 (Nat.lt_eq_cases _ _) ub) as [l|e].
      - intros x hx. right. exact (proj1 (short_law m c p a x hm hc hp l hx)).
      - subst a. exact (proj1 (block_law m c p hm hc hp)). }
    split.
    + intros z hz. change (In z (Strip true m a++Sheet true m t)) in hz.
      apply in_app_iff in hz. destruct hz as [e|e];[apply lim,e|apply wt,e].
    + assert (h1:forall x,hits (Sheet true m (a::t)) x=hits (Strip true m a) x+hits (Sheet true m t) x)
        by (intro x;apply hits_app).
      rewrite !h1.
      destruct (Nat.eq_dec a (Span c p)) as [e|e].
      * subst a. pose proof (proj2 (block_law m c p hm hc hp)) as [x y].
        change (hits (Strip true m (Span c p)) (Crown m c p)=S p) in x.
        change (hits (Strip true m (Span c p)) (Shelf m c p)=2) in y.
        assert (z:hits (Span c p::t) (Span c p)=S (hits t (Span c p)))
          by (unfold hits;cbn [count_occ];destruct (Nat.eq_dec (Span c p) (Span c p));congruence).
        rewrite x,y,z. split;[rewrite Nat.mul_succ_r;lia|]. split;[lia|].
        destruct st as [w|[f [g k]]];[left;lia|right;split;[exact f|split;[exact g|right;exact k]]].
      * assert (l:a<Span c p) by lia.
        assert (nn:hits (Strip true m a) (Crown m c p)=0).
        { apply hit_none. intro he.
          exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ (proj1 (short_law m c p a _ hm hc hp l he)) hh)). }
        assert (z:hits (a::t) (Span c p)=hits t (Span c p))
          by (unfold hits;cbn [count_occ];destruct (Nat.eq_dec a (Span c p));congruence).
        rewrite z,nn. split;[exact qt|]. split;[lia|].
        destruct (Nat.eq_dec (hits (Strip true m a) (Shelf m c p)) 0) as [no|yes].
        -- destruct st as [w|[f [g k]]];[left;lia|right;split;[exact f|split;[exact g|right;exact k]]].
        -- assert (hit:In (Shelf m c p) (Strip true m a)) by (apply hit_yes;lia).
           destruct (proj2 (short_law m c p a _ hm hc hp l hit) eq_refl) as [k [j b]].
           right. split;[exact k|]. split;[exact j|left;exact b].
Qed.

Lemma peaked m c p s v (h:Admits m s v) (hc:2<=c) (hp:p<=1) (hs:high s=Span c p) :
    Ridge v (Crown m c p) (Shelf m c p) /\
    hits v (Crown m c p)=(p+1)*hits s (Span c p) /\
    2*hits s (Span c p)<=hits v (Shelf m c p) /\
    (hits v (Shelf m c p)=2*hits s (Span c p) \/ (c=2 /\ p=1 /\ In 3 s)).
Proof.
  destruct h as [[hm _] [pos q]]. change (0<m) in hm.
  pose proof (high_in s pos) as hn. rewrite hs in hn. apply hit_yes in hn.
  assert (u:forall a, In a s -> a<=Span c p).
  { intros a f. rewrite <-hs. apply upper,f. }
  destruct (shape m c p hm hc hp s u) as [b [l [j t]]].
  assert (a:forall x,hits v x=hits (Sheet true m s) x) by
    exact (proj1 (Permutation_count_occ Nat.eq_dec _ _) q).
  rewrite !a. split;[|exact (conj l (conj j t))].
  apply identify.
  - pose proof (step_less m c p hm hc hp).
    assert (0<Step m p) by (unfold Step,times,successor;nia).
    unfold Shelf,minus. lia.
  - intros z e. apply b. exact (Permutation_in _ q e).
  - rewrite a,l. nia.
  - right. rewrite a. lia.
Qed.

Theorem peak_law : PeakLaw.
Proof.
  intros m s v c p h hc hp hs.
  destruct (peaked m c p s v h hc hp hs) as [a [b [d _]]].
  rewrite Nat.add_1_r in b. exact (conj a (conj b d)).
Qed.

Lemma tiny m s v (h:Admits m s v) (hs:high s=2) : forall z,In z v -> z=m*2.
Proof.
  intros z hz. pose proof (Permutation_in _ (proj2 (proj2 h)) hz) as e.
  unfold Sheet,useAll in e. apply in_flat_map in e. destruct e as [a [ha e]].
  assert (k:2<=a) by exact (proj1 (proj2 (proj1 h) _ ha)).
  pose proof (upper s a ha). assert (a=2) by lia. subst a.
  change (In z [m*(1*2);m*(2*1)]) in e.
  destruct e as [<-|[<-|[]]];reflexivity.
Qed.

Lemma contains m a s v (h:Admits m s v) (ha:In a s) : In (m*a) v.
Proof.
  eapply Permutation_in;[apply Permutation_sym;exact (proj2 (proj2 h))|].
  unfold Sheet,useAll. apply in_flat_map. exists a. split;[exact ha|].
  exact (foot_law true m a (proj1 (proj2 (proj1 h) a ha))).
Qed.

Theorem flat_law : FlatLaw.
Proof.
  intros m s v h hs. unfold eqN,two in hs.
  pose proof (high_in s (proj1 (proj2 h))) as a. rewrite hs in a.
  apply identify.
  - change (0<m*2). pose proof (proj1 (proj1 h)) as p. unfold ltN,zero in p. lia.
  - intros z he. left. exact (tiny _ _ _ h hs z he).
  - apply hit_yes. exact (contains _ _ _ _ h a).
  - left;reflexivity.
Qed.

Lemma odd_peak m s v (h:Admits m s v) c (hc:2<=c) (hs:high s=Span c 0) : Tall v m.
Proof.
  destruct (peaked m c 0 s v h hc ltac:(lia) hs) as [[u z] [eq [_ t]]].
  unfold Tall,both,eqN,minus,times,ltN,three,two in *.
  rewrite z,u,eq. destruct t as [e|[_ [e _]]];[|discriminate].
  pose proof (proj1 (proj1 h)) as hm. change (0<m) in hm.
  split;[unfold Crown,times,addN;apply Nat.mul_lt_mono_pos_l;nia|].
  split;[|lia]. pose proof (step_less m c 0 hm hc ltac:(lia)) as k.
  unfold Shelf,minus. change (m*1<Crown m c 0) in k.
  change (Crown m c 0-(Crown m c 0-m*1)=m). lia.
Qed.

Lemma even_peak m s v (h:Admits m s v) c (hc:2<=c) (hs:high s=Span c 1) : Wide v m.
Proof.
  destruct (peaked m c 1 s v h hc ltac:(lia) hs) as [[u z] [eq [_ t]]].
  unfold Wide,both,eqN,minus,times,leN,six,two,three in *.
  rewrite z,u,eq. pose proof (proj1 (proj1 h)) as hm. change (0<m) in hm.
  split;[unfold Crown,times,addN;apply Nat.mul_le_mono_l;nia|]. split.
  - pose proof (step_less m c 1 hm hc ltac:(lia)) as k.
    change (m*2<Crown m c 1) in k.
    change (Crown m c 1-(Crown m c 1-m*2)=m*2). lia.
  - destruct t as [e|[e [_ hit]]];[left;exact e|].
    subst c. right. split;[reflexivity|exact (contains _ _ _ _ h hit)].
Qed.

Theorem profile_law : ProfileLaw.
Proof.
  intros m s v h.
  pose proof (high_in s (proj1 (proj2 h))) as x.
  assert (hx:2<=high s) by exact (proj1 (proj2 (proj1 h) _ x)).
  destruct (Nat.eq_dec (high s) 2) as [e|e].
  - left. exact (flat_law m s v h e).
  - right. pose proof (Nat.div_mod (high s) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (high s) 2 ltac:(lia)).
    destruct (Nat.eq_dec (high s mod 2) 1).
    + left. apply (odd_peak _ _ _ h (high s/2+1));unfold Span,minus,one,addN;lia.
    + right. apply (even_peak _ _ _ h (high s/2));unfold Span,minus,one,addN;lia.
Qed.

Lemma top_pos m s v (h:Admits m s v) : 0<hits v (high v).
Proof.
  apply hit_yes,high_in.
  pose proof (contains _ _ _ _ h (high_in s (proj1 (proj2 h)))) as k.
  destruct v;[contradiction|cbn;lia].
Qed.

Lemma by_profile v m (hm:0<m) (a:0<hits v (high v))
    (t:LowPair v m \/ Tall v m \/ Wide v m) : ReadScale v=m.
Proof.
  unfold ReadScale,Formula,Twin,choose,orB,atLeast,sameN,ratio,minus,times,two,three.
  unfold LowPair,Ridge,Tall,Wide,both,eqN,leN,ltN,minus,times,three,six,zero,two,either in t.
  destruct t as [[h b]|[[g [b n]]|[w [b n]]]].
  - rewrite b,h,Nat.sub_0_r.
    assert (e:(m*2<=?3*(m*2))=true) by (apply Nat.leb_le;lia).
    rewrite e,orb_true_r,Nat.div_mul;lia.
  - rewrite b.
    assert (ne:(hits v (high v)=?hits v (below v (high v)))=false) by (apply Nat.eqb_neq;lia).
    assert (ng:(high v<=?3*m)=false) by (apply Nat.leb_gt;lia).
    rewrite ne,ng. reflexivity.
  - rewrite b.
    assert (e:((hits v (high v)=?hits v (below v (high v))) || (high v<=?3*(m*2)))=true).
    { rewrite orb_true_iff,Nat.eqb_eq,Nat.leb_le. destruct n as [k|[k _]];lia. }
    rewrite e,Nat.div_mul;lia.
Qed.

Theorem bit_law : BitLaw.
Proof.
  intros m s v h.
  exact (by_profile _ _ (proj1 (proj1 h)) (top_pos _ _ _ h) (profile_law _ _ _ h)).
Qed.

Theorem window_law : WindowLaw.
Proof.
  assert (l:Valid [2] Copper) by (apply valid_rows;try reflexivity;cbn;lia).
  assert (r:Valid [] Olive) by (apply valid_rows;try reflexivity;cbn;lia).
  split;[split;[exact l|apply Permutation_refl]|].
  split;[split;[exact r|apply Permutation_refl]|].
  split;[reflexivity|]. split.
  - split;[reflexivity|]. split;[reflexivity|]. split;reflexivity.
  - change (false<>true). discriminate.
Qed.

Theorem need_law : NeedLaw.
Proof.
  intros f h. destruct window_law as [l [r [_ [[_ [x [y _]]] _]]]].
  assert (b:f (high LeftMail) (below LeftMail (high LeftMail))=2) by exact (h _ _ _ l).
  unfold eqN in x,y. rewrite y,x in b.
  assert (k:f (high RightMail) (below RightMail (high RightMail))=1) by exact (h _ _ _ r).
  congruence.
Qed.

Theorem divisor_law : DivisorLaw.
Proof.
  intros v x. change (Nat.divide x (divisor v) <-> forall z,In z v -> Nat.divide x z).
  induction v as [|a t ih].
  - split;[intros z y h;contradiction|intros;apply Nat.divide_0_r].
  - cbn [divisor]. split.
    + intros h z [<-|p].
      * eapply Nat.divide_trans;[exact h|apply Nat.gcd_divide_l].
      * apply ih;[eapply Nat.divide_trans;[exact h|apply Nat.gcd_divide_r]|exact p].
    + intro h. apply Nat.gcd_greatest.
      * apply h. left. reflexivity.
      * apply ih. intros z p. apply h. right. exact p.
Qed.

Lemma divides_all m s v (h:Admits m s v) : Nat.divide m (divisor v).
Proof.
  apply (proj2 (divisor_law _ _)). intros z hz.
  pose proof (Permutation_in z (proj2 (proj2 h)) hz) as q.
  unfold Sheet,useAll in q. apply in_flat_map in q. destruct q as [a [_ e]].
  destruct (proj1 (value_law _ _ _) e) as [i [_ r]]. unfold eqN in r.
  rewrite r. unfold Weight,times. apply Nat.divide_factor_l.
Qed.

Lemma divides_gap m s v (h:Admits m s v) :
    Nat.divide (divisor v) (high v - below v (high v)).
Proof.
  pose proof (proj1 (divisor_law v (divisor v)) (Nat.divide_refl _)) as p.
  apply Nat.divide_sub_r.
  - apply p,hit_yes. exact (top_pos _ _ _ h).
  - unfold below. set (u:=filter (fun z=>z<?high v) v).
    destruct (Nat.eq_dec (length u) 0) as [e|e].
    + apply length_zero_iff_nil in e. rewrite e. apply Nat.divide_0_r.
    + apply p. pose proof (high_in u ltac:(lia)) as f.
      unfold u in *. apply filter_In in f. exact (proj1 f).
Qed.

Theorem grid_law : GridLaw.
Proof.
  intros m s v h. pose proof (divides_gap _ _ _ h) as a.
  pose proof (divides_all _ _ _ h) as b.
  assert (p:Nat.divide (divisor v) (m*2)).
  { pose proof (profile_law _ _ _ h) as t.
    unfold LowPair,Ridge,Tall,Wide,both,eqN,times,minus,two,zero,either in t.
    destruct t as [[u q]|[[_ [z _]]|[_ [z _]]]].
    - rewrite q,u,Nat.sub_0_r in a. exact a.
    - rewrite z in a. eapply Nat.divide_trans;[exact a|apply Nat.divide_factor_l].
    - rewrite z in a. exact a. }
  destruct b as [z e]. destruct p as [k p].
  assert (hp:0<m) by exact (proj1 (proj1 h)).
  assert (t:2=k*z) by (apply (proj1 (Nat.mul_cancel_l _ _ m ltac:(lia)));rewrite e in p;nia).
  assert (k<>0) by (intro eg;subst k;discriminate).
  assert (z<>0) by (intro eg;subst z;rewrite Nat.mul_0_r in t;discriminate).
  assert (z<=2) by nia.
  unfold either,eqN,times,two. assert (f:z=1 \/ z=2) by lia. destruct f;subst z;lia.
Qed.

Lemma skip_bin v m (p:0<m) (e:high v - below v (high v)=m*2) :
    hits v (high v-m)=0.
Proof.
  apply hit_none. intro named.
  assert (k:high v-m<=below v (high v)).
  { apply upper,filter_In. split;[exact named|apply Nat.ltb_lt;lia]. }
  lia.
Qed.

Theorem second_law : SecondLaw.
Proof.
  intros m s v h. assert (pos:0<m) by exact (proj1 (proj1 h)).
  pose proof (top_pos m s v h) as p.
  pose proof (divides_gap m s v h) as gd.
  pose proof (profile_law m s v h) as all.
  unfold LowPair,Ridge,Tall,Wide,both,eqN,ltN,leN,times,minus,two,three,six,zero,either in all.
  unfold GridRead,choose,eqN,orB,sameN,minus,two,ratio.
  destruct (grid_law m s v h) as [e|e].
  - change (divisor v=m) in e. rewrite e.
    assert (q:high v<>m /\ hits v (high v)<>hits v (high v-m)).
    { destruct all as [f|[[a [b c]]|[a [b _]]]].
      - assert (d:Nat.divide (m*2) (divisor v)).
        { apply (proj2 (divisor_law _ _)). intros z y.
          pose proof (upper _ _ y) as hz. destruct (Nat.eq_dec z (high v)) as [u|u].
          - rewrite u,(proj1 f). apply Nat.divide_refl.
          - assert (k:z<=below v (high v)).
            { apply upper,filter_In. split;[exact y|apply Nat.ltb_lt;lia]. }
            rewrite (proj2 f) in k. replace z with 0 by lia. apply Nat.divide_0_r. }
        rewrite e in d. destruct d as [n d]. destruct n;nia.
      - replace (high v-m) with (below v (high v)) by lia. lia.
      - rewrite (skip_bin v m pos b). lia. }
    destruct q as [l r]. apply Nat.eqb_neq in l,r. rewrite l,r. reflexivity.
  - change (divisor v=m*2) in e. rewrite e.
    assert (q:high v=m*2 \/ hits v (high v)=hits v (high v-m*2)).
    { destruct all as [f|[[_ [b _]]|[_ [b c]]]].
      - left;exact (proj1 f).
      - rewrite b,e in gd. destruct gd as [n gd]. destruct n;nia.
      - right. destruct c as [c|[_ hit]].
        + replace (high v-m*2) with (below v (high v)) by lia. symmetry;exact c.
        + pose proof (proj1 (divisor_law v _) (Nat.divide_refl _) _ hit) as d.
          rewrite e in d. destruct d as [n d].
          assert (3=2*n) by (apply (proj1 (Nat.mul_cancel_l _ _ m ltac:(lia)));nia). lia. }
    rewrite Nat.div_mul by lia.
    destruct q as [a|a];apply Nat.eqb_eq in a;rewrite a;[reflexivity|rewrite orb_true_r;reflexivity].
Qed.

Lemma from_office r s v (h:Origin r s v) : Admits (timesAll r) s v.
Proof.
  pose proof (proj1 (proj2 (proj2 (proj1 h)))) as n. unfold leN,three in n.
  split;[exact (proj2 (width_law _ _ (proj1 h)))|].
  split;[unfold ltN,zero;lia|exact (proj2 h)].
Qed.

Theorem cross_law : CrossLaw.
Proof.
  intros r s u v [z [q p]].
  pose proof (from_office r s v (conj z p)) as t.
  pose proof (scale_law r u (proj1 z) q) as e.
  unfold eqN in *. rewrite e. split;[symmetry;exact (bit_law _ _ _ t)|
    symmetry;exact (second_law _ _ _ t)].
Qed.

Theorem peeling_law : PeelingLaw.
Proof.
  intros m s v h. pose proof (bit_law _ _ _ h) as b. unfold eqN in b.
  unfold Factors. rewrite b. exact (recover_law lit m s v (proj1 h) (proj2 (proj2 h))).
Qed.

Theorem necessity_law : NecessityLaw.
Proof.
  intros r s v h. pose proof (from_office _ _ _ h) as z.
  split;[symmetry;exact (bit_law _ _ _ z)|apply Permutation_sym;exact (peeling_law _ _ _ z)].
Qed.

Lemma companion m (hm:0<m) : timesAll (Partner m)=m /\ forall x,In x (Partner m) -> 2<=x.
Proof.
  unfold Partner,chooseRow,sameN,one,push,blank. destruct (m=?1) eqn:e.
  - apply Nat.eqb_eq in e. subst m. split;[reflexivity|intros;contradiction].
  - apply Nat.eqb_neq in e. split;[cbn [timesAll];lia|intros x [<-|[]];lia].
Qed.

Lemma transfer r s t u v (h:Origin r s v) (w:Valid t u)
    (p:timesAll r=timesAll t) (z:sameBag s u) : Origin t u v.
Proof.
  split;[exact w|]. destruct h as [_ hp]. rewrite p in hp.
  exact (Permutation_trans hp (Permutation_flat_map _ z)).
Qed.

Theorem completion_law : CompletionLaw.
Proof.
  intros v [r [s e]]. destruct (necessity_law _ _ _ e) as [n z].
  unfold eqN in n. assert (hm:0<ReadScale v) by
    (rewrite <-n;exact (proj1 (proj1 (from_office _ _ _ e)))).
  destruct (companion _ hm) as [f q]. eapply transfer;[exact e| |rewrite f;exact n|exact z].
  split;[exact q|]. split.
  - intros a ha. apply (proj1 (proj2 (proj1 e))).
    eapply Permutation_in;[apply Permutation_sym;exact z|exact ha].
  - unfold total. rewrite <- (Permutation_length z). exact (proj2 (proj2 (proj1 e))).
Qed.

Theorem choices_law : ChoicesLaw.
Proof.
  intros r s v. split.
  - intro e. split;[exists r,s;exact e|split;[exact (proj1 e)|apply necessity_law,e]].
  - intros [w [f [k y]]]. pose proof (completion_law _ w) as h.
    destruct (necessity_law _ _ _ h) as [e _]. unfold eqN in e,k.
    eapply transfer;[exact h|exact f|rewrite e,k;reflexivity|apply Permutation_sym,y].
Qed.

Lemma check_ok v : Confirm v=true <->
    0<ReadScale v /\ (forall a,In a (Factors v) -> 2<=a) /\
    3<=length (Factors v) /\ oddN (length (Factors v))=true /\
    sameBag v (Sheet lit (ReadScale v) (Factors v)).
Proof.
  unfold Confirm,andB,atLeast,one,three,longEnough,total.
  rewrite !andb_true_iff,!Nat.leb_le,forallb_forall.
  pose proof (equality_law v (Sheet lit (ReadScale v) (Factors v))) as e.
  unfold iffP,eqB,lit in e. unfold lit. rewrite e.
  assert (u:(forall a,In a (Factors v) -> (2<=?a)=true) <->
             (forall a,In a (Factors v) -> 2<=a)).
  { split;intros t a ha;apply Nat.leb_le,t,ha. }
  rewrite u. tauto.
Qed.

Theorem decision_law : DecisionLaw.
Proof.
  intro v. split.
  - intro yes. destruct (proj1 (check_ok v) yes) as [hm [q [k [d z]]]].
    destruct (companion _ hm) as [p t].
    exists (Partner (ReadScale v)),(Factors v).
    split;[exact (conj t (conj q (conj k d)))|rewrite p;exact z].
  - intro w. pose proof (completion_law v w) as h.
    pose proof (proj1 (necessity_law _ _ _ h)) as e. unfold eqN in e.
    pose proof (proj1 (proj1 (from_office _ _ _ h))) as p.
    destruct h as [[_ [q [k d]]] z]. rewrite e in p,z.
    exact (proj2 (check_ok v) (conj p (conj q (conj k (conj d z))))).
Qed.

Theorem no_law : NoLaw.
Proof.
  intro v. pose proof (decision_law v) as h.
  unfold iffP,eqB,deny,lit,off in *. destruct (Confirm v);split;
    try discriminate;try reflexivity;intro z;[exfalso;apply z,h;reflexivity|intro p;apply h in p;discriminate].
Qed.

Lemma row_size (r:Row) (h:forall a,In a r -> 2<=a) :
    length r<=mass r /\ (r=[] /\ timesAll r=1 \/ 2<=timesAll r).
Proof.
  induction r as [|b t ih].
  - split;[cbn;lia|left;split;reflexivity].
  - pose proof (h b (or_introl eq_refl)) as x.
    destruct (ih (fun a ha=>h a (or_intror ha))) as [p q].
    cbn [mass timesAll length]. split;[lia|]. right. destruct q as [[_ e]|z];nia.
Qed.

Theorem product_law : ProductLaw.
Proof.
  intros r h. unfold both,leN,total,minus,one,eqN,iffP in *.
  induction r as [|a t ih].
  - cbn. lia.
  - assert (x:2<=a) by exact (h a (or_introl eq_refl)).
    assert (q:forall b,In b t -> 2<=b) by exact (fun b hb=>h b (or_intror hb)).
    destruct (row_size t q) as [p d]. destruct (ih q) as [b _].
    cbn [mass timesAll length]. destruct d as [[e _]|z].
    + subst t. cbn. lia.
    + assert (j:a+timesAll t<=a*timesAll t) by nia.
      destruct t as [|b1 r].
      * cbn in z. lia.
      * cbn [length] in b,p|-*. lia.
Qed.

Lemma mass_perm r s (p:sameBag r s) : mass r=mass s.
Proof. induction p;cbn [mass];lia. Qed.

Lemma tall_partner m : mass (Partner m)-length (Partner m)=m-1.
Proof.
  unfold Partner,chooseRow,sameN,one,push,blank. destruct (m=?1) eqn:e.
  - apply Nat.eqb_eq in e. subst m. reflexivity.
  - cbn. lia.
Qed.

Theorem floor_law : FloorLaw.
Proof.
  intros r s v h. destruct (necessity_law _ _ _ h) as [n z]. unfold eqN in n.
  pose proof (product_law r (proj1 (proj1 h))) as t.
  unfold both,leN,minus,total,one,eqN,iffP in t.
  unfold both,leN,eqN,iffP,Quote,Drawers,times,minus,total,addN,two,one.
  rewrite tall_partner,<-n,<- (mass_perm _ _ z),<- (Permutation_length z). lia.
Qed.

Theorem budget_law : BudgetLaw.
Proof.
  intros v n h. split.
  - intro ok. exact (ok _ _ (completion_law v h)).
  - intros bn r s o. exact (Nat.le_trans _ _ _ (proj1 (floor_law r s v o)) bn).
Qed.

Theorem three_law : ThreeLaw.
Proof.
  split;[split;[apply valid_rows;try reflexivity;cbn;lia|apply Permutation_refl]|].
  split;[split;[apply valid_rows;try reflexivity;cbn;lia|apply Permutation_refl]|].
  split;[split;[apply valid_rows;try reflexivity;cbn;lia|apply Permutation_refl]|].
  change (15<17 /\ 17=17 /\ 17<23). lia.
Qed.

Theorem expose_law : ExposeLaw.
Proof. intros u v [r [s f]]. exact (cross_law r s u v f). Qed.

Lemma scale_strip k m a :
    map (fun x=>k*x) (Strip true m a) = Strip true (k*m) a.
Proof.
  change (map (fun x=>k*x) (flat_map (AtIndex true m a) (seq 0 a)) =
    flat_map (AtIndex true (k*m) a) (seq 0 a)).
  generalize (seq 0 a). intro t. induction t as [|i r ih];[reflexivity|].
  cbn [flat_map]. rewrite !weight_at,map_app,ih. cbn [map].
  unfold Weight,times. rewrite Nat.mul_assoc. reflexivity.
Qed.

Theorem map_law : MapLaw.
Proof.
  intros k m s. change (map (fun x=>k*x) (Sheet true m s)=Sheet true (k*m) s).
  induction s as [|a s ih];[reflexivity|].
  change (map (fun x=>k*x) (Strip true m a++Sheet true m s)=
    Strip true (k*m) a++Sheet true (k*m) s).
  rewrite map_app,scale_strip,ih. reflexivity.
Qed.

Theorem amplify_law : AmplifyLaw.
Proof.
  intros r s v k h hk.
  assert (m:0<timesAll r) by exact (proj1 (proj1 (from_office _ _ _ h))).
  destruct (companion (k*timesAll r) ltac:(apply Nat.mul_pos_pos;[exact hk|assumption])) as [p t].
  split;[exact (conj t (proj2 (proj1 h)))|].
  change (sameBag (map (fun x=>k*x) v) (Sheet true (timesAll (Partner (k*timesAll r))) s)).
  rewrite p. pose proof (map_law k (timesAll r) s) as e.
  unfold eqR,Multiply,mapN,times,lit in e. rewrite <-e.
  apply Permutation_map. exact (proj2 h).
Qed.

Theorem multiply_law : MultiplyLaw.
Proof.
  intros v k [r [s e]] hk. pose proof (amplify_law r s v k e hk) as h.
  destruct (necessity_law _ _ _ e) as [n z].
  destruct (necessity_law _ _ _ h) as [g b].
  assert (a:0<timesAll r) by exact (proj1 (proj1 (from_office _ _ _ e))).
  destruct (companion (k*timesAll r) ltac:(apply Nat.mul_pos_pos;[exact hk|assumption])) as [p _].
  split;[eexists;exists s;exact h|]. split.
  - unfold eqN,times in *. rewrite p,n in g. symmetry. exact g.
  - exact (Permutation_trans (Permutation_sym b) z).
Qed.

Theorem detached_law : DetachedLaw.
Proof.
  intros u v k [r [s h]] hk a.
  pose proof (conj (proj1 h) (proj2 (proj2 h))) as z0.
  assert (z:Origin r s v) by exact z0.
  assert (w:Works v) by (exists r,s;exact z).
  pose proof (proj1 (cross_law r s u v h)) as e.
  pose proof (proj1 (expose_law _ _ a)) as b. change (1<k) in hk.
  pose proof (proj1 (proj2 (multiply_law v k w ltac:(unfold ltN,zero;lia)))) as f.
  pose proof (proj1 (necessity_law r s v z)) as g.
  assert (y:0<timesAll r) by exact (proj1 (proj1 (width_law _ _ (proj1 h)))).
  unfold eqN,times in *. nia.
Qed.

From Stdlib Require Import Arith Lia.
Require Import RunNames LineItems.

Fixpoint accMass (a : View) (j : nat) :=
  match j with 0 => 0 | S i => accMass a i + a i end.

Definition subN (x y : nat) := x - y.
Definition mulN (x y : nat) := x * y.

Definition Panel : nat -> View -> View -> View -> View -> Prop :=
fun n a b s y => both
  (allN (fun i => implies (leN i n) (eqN (a i) (addN (s i) (y i)))))
  (both (eqN (b zero) (s zero))
  (both (allN (fun i => implies (ltN i n)
    (eqN (b (successor i)) (addN (y i) (s (successor i))))))
    (eqN (b (successor n)) (y n))))
.

Definition Possible : nat -> View -> View -> Prop :=
fun n a b => someMap (fun s => someMap (fun y => Panel n a b s y))
.

Definition Fits : nat -> View -> View -> Prop :=
fun n a b => both
  (eqN (accMass a (successor n)) (accMass b (successor (successor n))))
  (allN (fun i => implies (leN i n) (both
    (leN (accMass a i) (accMass b (successor i)))
    (leN (accMass b (successor i)) (accMass a (successor i))))))
.

Definition Silent : View -> View -> View :=
fun a b i => subN (accMass b (successor i)) (accMass a i)
.

Definition Spoke : View -> View -> View :=
fun a b i => subN (accMass a (successor i)) (accMass b (successor i))
.

Definition Balanced : nat -> View -> View -> Prop :=
fun n b y => allN (fun i => implies (leN i n)
  (eqN (mulN (successor n) (y i)) (mulN (successor i) (b (successor i)))))
.

Definition Omit : nat -> View -> View -> Prop :=
fun n a b => allN (fun i => implies (leN i n)
  (eqN (mulN (successor n) (a i))
    (addN (mulN (subN (successor n) i) (b i)) (mulN (successor i) (b (successor i))))))
.

Definition Flips : View -> View -> nat -> Prop :=
fun s y k => someN (fun x => someN (fun z => both (leN x (s one))
  (both (leN z (y one)) (eqN k (addN (addN (y zero) (s two)) (addN x z))))))
.

Definition Span : View -> View -> nat -> Prop :=
fun s y k => both (leN (addN (y zero) (s two)) k)
  (leN k (addN (addN (y zero) (s two)) (addN (s one) (y one))))
.

Definition AtomTable : View -> View -> View -> Prop :=
fun c s y => both (eqN (s zero) (c zero)) (both (eqN (y zero) (c one))
  (both (eqN (s one) (addN (c two) (c four))) (both (eqN (y one) (addN (c three) (c five)))
  (both (eqN (s two) (c six)) (eqN (y two) (c (successor six)))))))
.

Definition Difference : View -> nat :=
fun c => addN (addN (c one) (c six)) (addN (c four) (c three))
.

Definition Realizes : View -> View -> nat -> Prop :=
fun a b k => someMap (fun s => someMap (fun y => someMap (fun c =>
  both (Panel two a b s y) (both (AtomTable c s y) (eqN (Difference c) k)))))
.

Definition Copiable : View -> View -> Prop :=
fun a b => Realizes a b zero
.

Definition Fold : View -> View -> Prop :=
fun a b => both (eqN (a zero) (b zero)) (both
  (eqN (a one) (addN (b one) (b two))) (eqN (a two) (b three)))
.

Definition RowThree : nat -> nat -> nat -> View :=
fun p q r i => choose (sameN i zero) p (choose (sameN i one) q r)
.

Definition RowFour : nat -> nat -> nat -> nat -> View :=
fun p q r t i => choose (sameN i three) t (RowThree p q r i)
.

Definition FlatOld : View :=
RowThree zero one zero
.

Definition PeachOnly : View :=
RowFour zero zero one zero
.

Definition PearOnly : View :=
RowFour zero one zero zero
.

Definition RepeatMass : nat -> View -> View :=
fun n b i => mulN (successor n) (b i)
.

Definition RemovedSilent : nat -> View -> View :=
fun n b i => mulN (subN (successor n) i) (b i)
.

Definition RemovedVoice : View -> View :=
fun b i => mulN (successor i) (b (successor i))
.

Definition RandomDrop : nat -> View -> View :=
fun n b i => addN (RemovedSilent n b i) (RemovedVoice b i)
.

Definition DeskA : View :=
RowThree 76 72 44
.

Definition DeskB : View :=
RowFour 55 63 45 29
.

Definition CrossingLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun y => allN (fun i =>
  implies (Panel n a b s y) (implies (leN i n)
    (both (eqN (accMass b (successor i)) (addN (accMass a i) (s i)))
      (eqN (accMass a (successor i)) (addN (accMass b (successor i)) (y i)))))))))))
.

Definition NecessaryLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun y =>
  implies (Panel n a b s y) (Fits n a b))))))
.

Definition BuildLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b =>
  implies (Fits n a b) (Panel n a b (Silent a b) (Spoke a b)))))
.

Definition CompatibilityLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b =>
  iffP (Possible n a b) (Fits n a b))))
.

Definition RecoverLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun y => allN (fun i =>
  implies (Panel n a b s y) (implies (leN i n)
    (both (eqN (s i) (Silent a b i)) (eqN (y i) (Spoke a b i))))))))))
.

Definition UniqueLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun y => allMap (fun u => allMap (fun v => allN (fun i =>
  implies (Panel n a b s y) (implies (Panel n a b u v)
    (implies (leN i n) (both (eqN (s i) (u i)) (eqN (y i) (v i)))))))))))))
.

Definition OmitLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun y =>
  implies (Panel n a b s y) (iffP (Omit n a b) (Balanced n b y)))))))
.

Definition ProjectionLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun c => allMap (fun b => allN (fun i =>
  implies (Omit n a b) (implies (Omit n c b)
    (implies (leN i n) (eqN (a i) (c i)))))))))
.

Definition RandomLaw : Prop :=
allN (fun n => allMap (fun b =>
  both (Panel n (RandomDrop n b) (RepeatMass n b) (RemovedSilent n b) (RemovedVoice b))
    (Omit n (RandomDrop n b) (RepeatMass n b))))
.

Definition IntervalLaw : Prop :=
allMap (fun s => allMap (fun y => allN (fun k =>
  iffP (Flips s y k) (Span s y k))))
.

Definition AtomsLaw : Prop :=
allMap (fun s => allMap (fun y => allN (fun k =>
  iffP (someMap (fun c => both (AtomTable c s y) (eqN (Difference c) k)))
    (Flips s y k))))
.

Definition SharpLaw : Prop :=
allMap (fun a => allMap (fun b => allN (fun k =>
  iffP (Realizes a b k)
    (both (Fits two a b) (Span (Silent a b) (Spoke a b) k)))))
.

Definition CopyLaw : Prop :=
allMap (fun a => allMap (fun b =>
  iffP (Copiable a b) (Fold a b)))
.

Definition ReverseLaw : Prop :=
allMap (fun a => allMap (fun b =>
  implies (Fold a b) (iffP (eqN (b one) (b two))
    (both (eqN (a one) (mulN two (b one))) (eqN (a one) (mulN two (b two)))))))
.

Definition ClashLaw : Prop :=
allMap (fun a => allMap (fun b =>
  implies (Copiable a b) (iffP (Omit two a b)
    (both (eqN (b one) zero) (eqN (b two) zero)))))
.

Definition ForkLaw : Prop :=
both (Copiable FlatOld PeachOnly) (both (Copiable FlatOld PearOnly)
    (neN (PeachOnly two) (PearOnly two)))
.

Definition DustLaw : Prop :=
both (Omit two DeskA DeskB) (both (eqN (Spoke DeskA DeskB zero) 21)
  (allN (fun k => iffP (Realizes DeskA DeskB k)
    (both (leN 36 k) (leN k 108)))))
.



Theorem crossing_law : CrossingLaw.
Proof.
  intros n a b s y i h hi.
  unfold Panel,both,allN,implies,leN,ltN,eqN,addN,zero,successor in h.
  destruct h as [rows [first [step last]]].
  unfold leN in hi. unfold both,eqN,successor,addN.
  induction i as [|i ih].
  - specialize (rows 0 (Nat.le_0_l _)). cbn [accMass]. lia.
  - specialize (ih (ltac:(lia))). specialize (rows (S i) hi). specialize (step i hi).
    change (accMass b (S i) + b (S i) = accMass a (S i) + s (S i) /\
       accMass a (S i) + a (S i) = accMass b (S i) + b (S i) + y (S i)).
    lia.
Qed.

Theorem necessary_law : NecessaryLaw.
Proof.
  intros n a b s y h. split.
  - pose proof (proj2 (crossing_law _ _ _ _ _ n h (Nat.le_refl _))) as tail.
    pose proof (proj2 (proj2 (proj2 h))) as last.
    unfold eqN,successor,addN in tail,last. unfold eqN,successor.
    change (accMass a (S n)=accMass b (S n)+b (S n)). lia.
  - intros i hi. pose proof (crossing_law _ _ _ _ _ i h hi) as t.
    unfold both,eqN,leN,successor,addN in *. lia.
Qed.

Theorem build_law : BuildLaw.
Proof.
  intros n a b h.
  unfold Fits,both,eqN,allN,implies,leN,successor in h.
  destruct h as [totals cuts].
  unfold Panel,both,eqN,allN,implies,leN,ltN,zero,addN,Silent,Spoke,subN,successor.
  split.
  - intros i hi. specialize (cuts _ hi). cbn [accMass] in cuts |- *. lia.
  - split;[cbn [accMass];lia|]. split.
    + intros i hi. pose proof (cuts i (ltac:(lia))) as pre.
      specialize (cuts (S i) hi). cbn [accMass] in cuts,pre |- *. lia.
    + cbn [accMass] in totals |- *. lia.
Qed.

Theorem compatibility_law : CompatibilityLaw.
Proof.
  intros n a b. split.
  - intros [s [y h]]. exact (necessary_law _ _ _ _ _ h).
  - intro h. exists (Silent a b),(Spoke a b). exact (build_law n a b h).
Qed.

Theorem recover_law : RecoverLaw.
Proof.
  intros n a b s y i h hi. pose proof (crossing_law _ _ _ _ _ i h hi) as f.
  unfold both,eqN,Silent,Spoke,subN,successor,addN in *. lia.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros n a b s y u v i h g hi.
  destruct (recover_law _ _ _ _ _ i h hi) as [x z].
  destruct (recover_law _ _ _ _ _ i g hi) as [c d].
  unfold both,eqN in *. split;congruence.
Qed.

Lemma pieces n i x (hi:i <= S n) :
  S n*x=i*x+(S n-i)*x.
Proof. rewrite <- Nat.mul_add_distr_r. f_equal. lia. Qed.

Lemma quiet n a b s y (h:Panel n a b s y) i (hi:i<=n)
   (prev:forall j,i=S j -> S n*y j=S j*b (S j)) :
   S n*s i=(S n-i)*b i.
Proof.
  destruct i as [|j].
  - change (S n*s 0=S n*b 0). f_equal. symmetry. exact (proj1 (proj2 h)).
  - assert (step:b (S j)=y j+s (S j)) by exact (proj1 (proj2 (proj2 h)) j hi).
    pose proof (pieces n (S j) (b (S j)) (ltac:(lia))) as t.
    specialize (prev _ eq_refl).
    assert (u:S n*b (S j)=S n*y j+S n*s (S j)) by (rewrite step,Nat.mul_add_distr_l;reflexivity).
    lia.
Qed.

Theorem omit_law : OmitLaw.
Proof.
  intros n a b s y h.
  assert (row:forall i,i<=n -> S n*a i=S n*s i+S n*y i).
  { intros i hi. rewrite <- Nat.mul_add_distr_l. f_equal. exact (proj1 h i hi). }
  unfold iffP,Omit,Balanced,allN,implies,leN,eqN,mulN,addN,subN,successor.
  split.
  - intros pred i hi. induction i as [|j ih].
    + specialize (row _ hi). specialize (pred _ hi).
      pose proof (quiet _ _ _ _ _ h _ hi (ltac:(intros;lia))). lia.
    + assert (prev:forall k,S j=S k -> S n*y k=S k*b (S k)).
      { intros k e. injection e as e. subst k. apply ih. lia. }
      pose proof (quiet _ _ _ _ _ h _ hi prev). specialize (row _ hi). specialize (pred _ hi). lia.
  - intros bal i hi.
    rewrite (row i hi), (bal i hi). f_equal.
    apply (quiet _ _ _ _ _ h _ hi). intros j hj. apply bal. lia.
Qed.

Theorem projection_law : ProjectionLaw.
Proof.
  intros n a c b i f g hi. specialize (f i hi). specialize (g i hi).
  unfold eqN,mulN,successor in *. nia.
Qed.

Theorem random_law : RandomLaw.
Proof.
  intros n b.
  assert (pan:Panel n (RandomDrop n b) (RepeatMass n b) (RemovedSilent n b) (RemovedVoice b)).
  { repeat split;try reflexivity. intros i hi. exact (pieces n (S i) (b (S i)) (Nat.le_trans _ _ _ hi (Nat.le_succ_diag_r n))). }
  split;[exact pan|]. apply (proj2 (omit_law _ _ _ _ _ pan)).
  intros i hi. unfold RemovedVoice,RepeatMass,eqN,mulN,successor. nia.
Qed.

Theorem interval_law : IntervalLaw.
Proof.
  intros s y k. unfold iffP,Flips,Span,someN,both,eqN,leN,addN.
  split.
  - intros [x [z h]]. lia.
  - intros [l h]. set (u:=k-(y zero+s two)).
    exists (Nat.min u (s one)),(u-s one). lia.
Qed.

Theorem atoms_law : AtomsLaw.
Proof.
  intros s y k.
  unfold iffP,someMap,AtomTable,Difference,Flips,someN,both,eqN,leN,addN,
    zero,one,two,three,four,five,six,successor.
  split.
  - intros [c t]. exists (c 4),(c 3). lia.
  - intros [x [z h]].
    exists (fun i => match i with
      | 0 => s 0 | 1 => y 0 | 2 => s 1-x | 3 => z | 4 => x
      | 5 => y 1-z | 6 => s 2 | _ => y 2 end). cbn. lia.
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  intros a b k. split.
  - intros [s [y [c [h p]]]]. split;[exact (necessary_law _ _ _ _ _ h)|].
    assert (f:Flips s y k).
    { apply (proj1 (atoms_law _ _ _)). exists c. exact p. }
    apply (proj1 (interval_law _ _ _)) in f.
    assert (r:forall i,i<=2 -> s i=Silent a b i /\ y i=Spoke a b i).
    { intros i le. exact (recover_law _ _ _ _ _ i h le). }
    destruct (r 0 (ltac:(lia))) as [_ x]. destruct (r 1 (ltac:(lia))) as [u v].
    destruct (r 2 (ltac:(lia))) as [z _]. unfold Span,zero,one,two in *.
    rewrite <- x,<- z,<- u,<- v. exact f.
  - intros [h r]. apply (proj2 (interval_law _ _ _)) in r.
    apply (proj2 (atoms_law _ _ _)) in r. destruct r as [c t].
    exists (Silent a b),(Spoke a b),c. split;[exact (build_law _ _ _ h)|exact t].
Qed.

Lemma through_two (p:nat -> Prop) :
  (forall i,i<=2 -> p i) <-> p 0 /\ p 1 /\ p 2.
Proof.
  split.
  - intros h. repeat split;apply h;lia.
  - intros [x [y z]] i hi. assert (i=0 \/ i=1 \/ i=2) by lia.
    destruct H as [h|[h|h]];subst i;assumption.
Qed.

Theorem copy_law : CopyLaw.
Proof.
  intros a b. unfold Copiable,iffP,zero.
  pose proof (sharp_law a b 0) as eq. unfold iffP in eq. rewrite eq.
  unfold Fits,Fold,Span,Silent,Spoke,both,allN,implies,leN,eqN,subN,addN,
    zero,one,two,three,successor.
  rewrite through_two. cbn [accMass]. lia.
Qed.

Theorem reverse_law : ReverseLaw.
Proof.
  intros a b f. unfold Fold,both,eqN,addN,two in f.
  unfold iffP,eqN,both,mulN,two. lia.
Qed.

Theorem clash_law : ClashLaw.
Proof.
  intros a b c. apply (proj1 (copy_law _ _)) in c.
  unfold Fold,both,eqN,addN,zero,one,two,three in c.
  unfold iffP,Omit,allN,implies,both,eqN,leN,successor,addN,subN,mulN,zero,one,two.
  rewrite through_two. cbn. lia.
Qed.

Theorem fork_law : ForkLaw.
Proof.
  split;[apply (proj2 (copy_law _ _));repeat split;reflexivity|]. split.
  - apply (proj2 (copy_law _ _)). repeat split;reflexivity.
  - discriminate.
Qed.

Theorem dust_law : DustLaw.
Proof.
  split.
  - change (forall i,i<=2 -> 3*DeskA i=(3-i)*DeskB i+S i*DeskB (S i)).
    rewrite through_two. repeat split;reflexivity.
  - split;[reflexivity|]. intro k.
    assert (h:Fits two DeskA DeskB).
    { unfold Fits,both,eqN,allN,implies,leN,two.
      rewrite through_two. vm_compute. repeat split;lia. }
    pose proof (sharp_law DeskA DeskB k) as e.
    unfold iffP in e |- *. rewrite e. split.
    + intros [_ span]. exact span.
    + intro span. split;assumption || exact span.
Qed.

From Stdlib Require Import Arith Bool Lia.
Require Import RunNames.

Definition Seen := nat -> bool.
Definition Rule := Seen -> nat.
Definition allSeen (p : Seen -> Prop) := forall x,p x.
Definition allRule (p : Rule -> Prop) := forall f,p f.
Definition someRule (p : Rule -> Prop) := exists f,p f.
Definition empty : Seen := fun _ => false.
Definition subN (x y : nat) := x-y.
Definition least (x y : nat) := Nat.min x y.
Definition someSeen (p : Seen -> Prop) := exists x,p x.
Fixpoint count (n : nat) (x : Seen) : nat :=
  match n with 0 => 0 | S k => count k x+(if x k then 1 else 0) end.
Definition singleton (k : nat) : Seen := fun i => Nat.eqb i k.
Definition firstTwo : Seen := fun i => Nat.ltb i 2.

Definition Part : nat -> Seen -> Seen -> Prop :=
fun n x y => allN (fun i => implies (ltN i n) (implies (eqB (x i) lit) (eqB (y i) lit)))
.

Definition Join : Seen -> Seen -> Seen :=
fun x y i => orB (x i) (y i)
.

Definition Meet : Seen -> Seen -> Seen :=
fun x y i => andB (x i) (y i)
.

Definition Exact : nat -> Rule -> Rule -> Prop :=
fun n a b => allSeen (fun s => eqN (addN (a s) (b s)) (count n s))
.

Definition Safe : nat -> Rule -> Rule -> Prop :=
fun n a b => allSeen (fun s => allSeen (fun x => allSeen (fun y =>
  implies (Part n x s) (implies (Part n y s) (leN (addN (a x) (b y)) (count n s))))))
.

Definition Up : nat -> Rule -> Prop :=
fun n a => allSeen (fun x => allSeen (fun s => implies (Part n x s) (leN (a x) (a s))))
.

Definition Ready : nat -> Rule -> Rule -> Prop :=
fun n a b => both (Exact n a b) (Safe n a b)
.

Definition UnitBound : nat -> Rule -> Prop :=
fun n a => allSeen (fun x => allSeen (fun s => implies (Part n x s)
  (both (leN (a x) (a s)) (leN (addN (a s) (count n x)) (addN (a x) (count n s))))))
.

Definition Other : nat -> Rule -> Rule :=
fun n a x => subN (count n x) (a x)
.

Definition Named : nat -> Seen -> Rule :=
fun n owners x => count n (Meet owners x)
.

Definition Reserve : nat -> nat -> Rule :=
fun n limit x => least limit (count n x)
.

Definition Bad : nat -> Rule :=
fun n x => choose (sameN (count n x) one) one zero
.

Definition ValidLaw : Prop :=
allN (fun n => allRule (fun a => allRule (fun b => implies (Exact n a b)
  (iffP (Safe n a b) (both (Up n a) (Up n b))))))
.

Definition ExtensionLaw : Prop :=
allN (fun n => allRule (fun a =>
  iffP (someRule (fun b => Ready n a b))
    (both (eqN (a empty) zero) (UnitBound n a))))
.

Definition OtherLaw : Prop :=
allN (fun n => allRule (fun a => allRule (fun b =>
  implies (Ready n a b) (allSeen (fun x => eqN (b x) (Other n a x))))))
.

Definition BoundsLaw : Prop :=
allN (fun n => allRule (fun a => allRule (fun b => implies (Ready n a b)
  (allSeen (fun x => allSeen (fun y => both
    (leN (count n (Meet x y)) (addN (a x) (b y)))
    (leN (addN (a x) (b y)) (count n (Join x y)))))))))
.

Definition NamedLaw : Prop :=
allN (fun n => allSeen (fun owners =>
  Ready n (Named n owners) (Other n (Named n owners))))
.

Definition ExtremesLaw : Prop :=
allN (fun n => allSeen (fun x => allSeen (fun y =>
  both (eqN (addN (Named n (fun i => notB (x i)) x) (Other n (Named n (fun i => notB (x i))) y))
             (count n (Meet x y)))
       (eqN (addN (Named n x x) (Other n (Named n x) y)) (count n (Join x y))))))
.

Definition ReserveLaw : Prop :=
allN (fun n => allN (fun limit =>
  Ready n (Reserve n limit) (Other n (Reserve n limit))))
.

Definition FlexibleLaw : Prop :=
deny (someSeen (fun owners =>
  allSeen (fun x => eqN (Reserve two one x) (Named two owners x))))
.

Definition CounterLaw : Prop :=
both (Exact two (Bad two) (Other two (Bad two)))
     (deny (Safe two (Bad two) (Other two (Bad two))))
.

Lemma sub_self n x : Part n x x.
Proof. intros i hi h. exact h. Qed.

Lemma blank n : count n empty=0.
Proof.
  induction n as [|n ih];[reflexivity|].
  cbn [count empty]. rewrite ih. reflexivity.
Qed.

Lemma bottom n x : Part n empty x.
Proof. intros i _ h. discriminate. Qed.

Lemma less n x y (h : Part n x y) : count n x<=count n y.
Proof.
  induction n as [|n ih];[reflexivity|].
  assert (step : count n x<=count n y).
  { apply ih. intros i hi. apply h. unfold ltN in *. lia. }
  cbn [count]. destruct (x n) eqn:v.
  - rewrite (h n (Nat.lt_succ_diag_r _) v). unfold lit. lia.
  - destruct (y n);lia.
Qed.

Theorem valid_law : ValidLaw.
Proof.
  intros n a b agree. split.
  - intro safe. split;intros x s h;pose proof (agree s) as t.
    + pose proof (safe s x s h (sub_self _ _)) as u. unfold eqN,leN,addN in *. lia.
    + pose proof (safe s s x (sub_self _ _) h) as u. unfold eqN,leN,addN in *. lia.
  - intros [f g] s x y hx hy.
    rewrite <- (agree s). apply Nat.add_le_mono;[exact (f _ _ hx)|exact (g _ _ hy)].
Qed.

Lemma companion n a (z : a empty=zero) (u : UnitBound n a) : Ready n a (Other n a).
Proof.
  assert (small : forall x, a x<=count n x).
  { intro x. pose proof (proj2 (u empty x (bottom _ _))) as e. unfold leN,addN in e.
    rewrite blank,z in e. unfold zero in e. lia. }
  assert (full : Exact n a (Other n a)).
  { intro x. unfold eqN,addN,Other,subN. specialize (small x). lia. }
  split;[exact full|]. apply (proj2 (valid_law _ _ _ full)). split.
  - intros x s h. exact (proj1 (u _ _ h)).
  - intros x s h. pose proof (proj2 (u x s h)) as e.
    unfold leN,Other,subN,addN in *. lia.
Qed.

Theorem extension_law : ExtensionLaw.
Proof.
  intros n a. split.
  - intros [b [h s]]. destruct (proj1 (valid_law _ _ _ h) s) as [u v]. split.
    + pose proof (h empty) as e. unfold eqN,addN,zero in *. rewrite blank in e. lia.
    + intros x y part. split;[exact (u x y part)|].
      pose proof (h x). pose proof (h y). pose proof (v x y part).
      unfold eqN,leN,addN in *. lia.
  - intros [z u]. exists (Other n a). exact (companion n a z u).
Qed.

Theorem other_law : OtherLaw.
Proof.
  intros n a b h x. pose proof (proj1 h x). unfold eqN,addN,Other,subN in *. lia.
Qed.

Theorem bounds_law : BoundsLaw.
Proof.
  intros n a b [full safe] x y.
  destruct (proj1 (valid_law _ _ _ full) safe) as [u v]. split.
  - rewrite <- (full (Meet x y)). apply Nat.add_le_mono.
    + apply u. intros i hi h. exact (proj1 (proj1 (andb_true_iff _ _) h)).
    + apply v. intros i hi h. exact (proj2 (proj1 (andb_true_iff _ _) h)).
  - apply safe;intros i hi h;apply orb_true_iff; [left|right];exact h.
Qed.

Lemma by_owner n x y :
  Named n x y + Named n (fun i => notB (x i)) y=count n y.
Proof.
  unfold Named,Meet,andB,notB. induction n as [|n ih];[reflexivity|].
  cbn [count]. destruct (x n),(y n);cbn [andb negb];lia.
Qed.

Lemma named_up n owners : Up n (Named n owners).
Proof.
  intros a b sub. apply less. intros i hi h.
  destruct (proj1 (andb_true_iff _ _) h) as [u v].
  apply andb_true_iff. exact (conj u (sub i hi v)).
Qed.

Theorem named_law : NamedLaw.
Proof.
  intros n own.
  set (p:=Named n own). set (q:=Named n (fun i => notB (own i))).
  assert (h : Exact n p q) by (intro s;exact (by_owner _ _ _)).
  pose proof (proj2 (valid_law _ _ _ h) (conj (named_up n own) (named_up n (fun i => notB (own i))))) as u.
  assert (same : forall x,q x=Other n p x) by (intro x;exact (other_law _ _ _ (conj h u) x)).
  split.
  - intro x. rewrite <- same. exact (h x).
  - intros s x y a b. rewrite <- same. exact (u s x y a b).
Qed.

Lemma union_count n x y :
  count n x + count n y=count n (Meet x y)+count n (Join x y).
Proof.
  unfold Meet,Join,andB,orB. induction n as [|n ih];[reflexivity|].
  cbn [count]. destruct (x n),(y n);cbn [andb orb];lia.
Qed.

Lemma identical n x : Named n x x=count n x.
Proof.
  unfold Named,Meet,andB. induction n as [|n ih];[reflexivity|].
  cbn [count]. now rewrite ih,andb_diag.
Qed.

Theorem extremes_law : ExtremesLaw.
Proof.
  intros n x y.
  pose proof (by_owner n x x) as a.
  pose proof (by_owner n x y) as b.
  pose proof (union_count n x y) as c.
  pose proof (identical n x) as l.
  assert (u : count n (Meet x y)<=count n y).
  { apply less. intros i hi h. exact (proj2 (proj1 (andb_true_iff _ _) h)). }
  assert (e : count n (Meet x y)=Named n x y) by reflexivity.
  unfold both,eqN,addN,Other,subN. lia.
Qed.

Theorem reserve_law : ReserveLaw.
Proof.
  intros n lim. apply companion.
  - unfold Reserve,least,zero. rewrite blank. lia.
  - intros x y e. pose proof (less _ _ _ e). unfold Reserve,least,leN,addN,both. lia.
Qed.

Theorem flexible_law : FlexibleLaw.
Proof.
  intros [own h].
  pose proof (h (singleton 0)) as a. pose proof (h (singleton 1)) as b.
  pose proof (h firstTwo) as c.
  change (1=count 2 (Meet own (singleton 0))) in a.
  change (1=count 2 (Meet own (singleton 1))) in b.
  change (1=count 2 (Meet own firstTwo)) in c.
  unfold Meet,singleton,firstTwo,andB in a,b,c. cbn [count] in a,b,c.
  destruct (own 0),(own 1);discriminate.
Qed.

Theorem counter_law : CounterLaw.
Proof.
  assert (sum : Exact two (Bad two) (Other two (Bad two))).
  { intro s. unfold eqN,addN,Other,subN,Bad,choose,sameN,one,zero.
    destruct (Nat.eqb (count two s) 1) eqn:e;[apply Nat.eqb_eq in e|];lia. }
  split;[exact sum|]. intro safe.
  assert (seen : Part two (singleton 0) firstTwo).
  { intros i hi _. apply Nat.ltb_lt. exact hi. }
  pose proof (proj1 (proj1 (valid_law _ _ _ sum) safe) _ _ seen) as bad.
  change (1<=0) in bad. lia.
Qed.

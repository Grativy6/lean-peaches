From Stdlib Require Import Arith ZArith List Lia.
Require Import Distance27 Fixed27 Delivered Core27 Clean27.
Require RowScale.
Open Scope Z_scope.
Definition Panel := list Z.
Definition allV (p:Z->Prop) := forall x:nat,p (Z.of_nat x).
Definition allPanels (p:Panel->Prop) := forall q,valid q -> p q.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition deny (p:Prop) := ~p.
Definition iffP (p q:Prop) := p<->q.
Definition eqV (x y:Z) := x=y.
Definition leV (x y:Z) := x<=y.
Definition eqN (x y:nat) := x=y.
Definition leN (x y:nat) := (x<=y)%nat.
Definition consM (x:Z) (s:Panel) := x::s.
Definition emptyP : Panel := nil.
Definition subset (p q:Panel) := incl p q.
Definition size (p:Panel) := length p.
Definition inPanel (m:Z) (p:Panel) := In m p.
Definition written := Z.of_nat (RowScale.ways 27 7).
Definition firstTest := accepted first.
Definition secondTest := accepted second.
Definition anchor m := shows m truth=shows m (reference m).
Definition negative m a := reference m= -a.
Definition spacedBy p x y := (stride p|x-y).
Definition onMenu p := In p menu.
Definition special p := In p singles.
Definition volume := length menu.
Definition exceptions := length singles.
Definition shortCap n := forallb (fun p =>
   (negb ((length p<=?4)%nat) || (stride p<=?n))%bool) menu=true.
Definition recoverAll := survives all_counts.
Definition recoverTruth := survives only.

Definition west : Panel :=
  consM 22 (consM 23 (consM 25 (consM 26 (consM 27 (consM 29 (consM 31 (consM 32 (consM 34 emptyP))))))))
.

Definition east : Panel :=
  consM 23 (consM 25 (consM 26 (consM 27 (consM 29 (consM 31 (consM 32 (consM 33 (consM 34 emptyP))))))))
.

Definition patch : Panel :=
  consM 23 (consM 25 (consM 26 (consM 27 (consM 31 emptyP))))
.

Definition enough : Panel -> Prop :=
  fun p => either (subset west p) (subset east p)
.

Definition CountLaw : Prop :=
  both (eqV written 1285624) (eqV truth 1285624)
.

Definition NearLaw : Prop :=
  allV (fun x => iffP (near x) (both (leV 888031 x) (leV x 1332044)))
.

Definition AnchorLaw : Prop :=
  allV (fun m => given (leV 20 m) (given (leV m 34) (anchor m)))
.

Definition TwoLaw : Prop :=
  allV (fun x => iffP (firstTest x) (either (eqV x 989614) (eqV x 1285624)))
.

Definition OneLaw : Prop :=
  allV (fun x => iffP (secondTest x) (eqV x 1285624))
.

Definition RevealLaw : Prop :=
  both (negative 29 4) (both (eqV (shows 29 truth) 2) (eqV (shows 29 989614) 20))
.

Definition FirstLaw : Prop :=
  allV (fun x => iffP (firstTest x) (both (permitted x) (same first x truth)))
.

Definition SecondLaw : Prop :=
  allV (fun x => iffP (secondTest x) (both (permitted x) (same second x truth)))
.

Definition StrideLaw : Prop :=
  allPanels (fun p => allV (fun x => allV (fun y =>
    iffP (same p x y) (spacedBy p x y))))
.

Definition ActualLaw : Prop :=
  allPanels (fun p => iffP (only p) (leV 397594 (stride p)))
.

Definition UniformLaw : Prop :=
  allPanels (fun p => iffP (all_counts p) (leV 444014 (stride p)))
.

Definition DistinctLaw : Prop :=
  allPanels (fun p => iffP (special p)
    (both (onMenu p) (both (only p) (deny (all_counts p)))))
.

Definition ExampleLaw : Prop :=
  both (special patch) (both (eqV (stride patch) 417105)
    (both (permitted 888031) (both (permitted 1305136) (same patch 888031 1305136))))
.

Definition CensusLaw : Prop :=
  both (eqN volume 2048) (both (eqN exceptions 10)
    (both (eqN (sizeFive 397594) 114) (both (eqN (sizeFive 444014) 111) (shortCap 351509))))
.

Definition FiveLaw : Prop :=
  allPanels (fun p => given (onMenu p) (given (only p) (leN 5 (size p))))
.

Definition DamageLaw : Prop :=
  allPanels (fun p => iffP (decodes p) (recoverAll p))
.

Definition TargetLaw : Prop :=
  allPanels (fun p => iffP (identifies p) (recoverTruth p))
.

Definition CoreLaw : Prop :=
  allPanels (fun p => given (legal p) (iffP (decodes p) (enough p)))
.

Definition SpecificLaw : Prop :=
  allPanels (fun p => given (legal p) (iffP (identifies p) (enough p)))
.

Definition NineLaw : Prop :=
  allPanels (fun p => given (legal p) (given (identifies p) (leN 9 (size p))))
.

Definition WorkingLaw : Prop :=
  both (decodes west) (decodes east)
.

Definition LastLaw : Prop :=
  allPanels (fun p => given (legal p) (given (deny (inPanel 34 p)) (deny (identifies p))))
.

Theorem count_law : CountLaw.
Proof.
  exact (conj Fixed27.legal eq_refl).
Qed.

Theorem near_law : NearLaw.
Proof.
  intro x. unfold iffP,leV,both. rewrite size_rule. unfold permitted. lia.
Qed.

Theorem anchor_law : AnchorLaw.
Proof.
  exact (fun n => Fixed27.anchors (Z.of_nat n)).
Qed.

Theorem two_law : TwoLaw.
Proof.
  exact (fun n => Fixed27.exactly_two (Z.of_nat n)).
Qed.

Theorem one_law : OneLaw.
Proof.
  exact (fun n => Fixed27.exactly_one (Z.of_nat n)).
Qed.

Theorem reveal_law : RevealLaw.
Proof.
  exact Fixed27.reveal.
Qed.

Theorem first_law : FirstLaw.
Proof.
  exact (fun n=>Fixed27.first_spans (Z.of_nat n)).
Qed.

Theorem second_law : SecondLaw.
Proof.
  exact (fun n=>Fixed27.second_spans (Z.of_nat n)).
Qed.

Theorem stride_law : StrideLaw.
Proof.
  exact (fun p h x y=>Distance27.spaced p h (Z.of_nat x) (Z.of_nat y)).
Qed.

Theorem actual_law : ActualLaw.
Proof.
  exact Distance27.actual_price.
Qed.

Theorem uniform_law : UniformLaw.
Proof.
  exact Distance27.uniform_price.
Qed.

Theorem distinct_law : DistinctLaw.
Proof.
  exact (fun p _=>Clean27.singles_iff p).
Qed.

Theorem example_law : ExampleLaw.
Proof.
  exact Clean27.difference.
Qed.

Theorem census_law : CensusLaw.
Proof.
  exact Clean27.census.
Qed.

Theorem five_law : FiveLaw.
Proof.
  exact (fun p _=>Clean27.minimum p).
Qed.

Theorem damage_law : DamageLaw.
Proof.
  exact (fun p _=>Delivered.recover p).
Qed.

Theorem target_law : TargetLaw.
Proof.
  exact (fun p _=>Delivered.recover_actual p).
Qed.

Theorem core_law : CoreLaw.
Proof.
  exact (fun p _=>Core27.criterion p).
Qed.

Theorem specific_law : SpecificLaw.
Proof.
  exact (fun p _=>Core27.criterion_actual p).
Qed.

Theorem nine_law : NineLaw.
Proof.
  exact (fun p _=>Core27.price p).
Qed.

Theorem working_law : WorkingLaw.
Proof.
  exact Core27.lower.
Qed.

Theorem last_law : LastLaw.
Proof.
  exact (fun p _=>Core27.without_last p).
Qed.

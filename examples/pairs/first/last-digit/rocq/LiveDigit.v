From Stdlib Require Import List Arith PeanoNat Lia Bool ZArith.
Require Tape19 River19 Notebook NoFixed Children PairScreen Scale17 ReadPair Rivals DigitSight.
Open Scope nat_scope.
Local Opaque ReadPair.record.

Definition Path := nat->nat.
Definition Panel := nat->bool.
Definition Fact := nat->Prop.
Definition allN (f:nat->Prop) := forall i,f i.
Definition someN (f:nat->Prop) := exists i,f i.
Definition allPaths (f:Path->Prop) := forall v,f v.
Definition allPanels (f:Panel->Prop) := forall v,f v.
Definition allFacts (f:Fact->Prop) := forall v,f v.
Definition eqN (a b:nat) := a=b.
Definition leN (a b:nat) := a<=b.
Definition ltN (a b:nat) := a<b.
Definition plus (a b:nat) := a+b.
Definition remN (a b:nat) := a mod b.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition deny (p:Prop) := ~p.
Definition iffP (p q:Prop) := p<->q.
Definition given (p q:Prop) := p->q.
Definition checked (h:Panel) i := h i=true.
Definition trial := Tape19.agrees.
Definition size := Notebook.width.
Definition valid := Children.valid.
Definition notebook := Notebook.book.
Definition w := Notebook.west.
Definition e := Notebook.east.
Definition joins := Children.extends.
Definition child := Children.child.
Definition high := Children.newest.
Definition oldest := Children.older.
Definition lastOnly := Children.time.
Definition twoTests := Children.two_tests.
Definition decides := DigitSight.decides.
Definition slot := DigitSight.slot.
Definition pair19 n := ReadPair.seen 19%Z 1031%Z n.
Definition tests := ReadPair.record.
Definition answer := ReadPair.digit.
Definition learns := Rivals.Learns.
Definition gains := Rivals.LearnsAbout.
Definition knows := Rivals.Knows.
Definition third := Rivals.child.
Definition continuation := Rivals.possible.
Definition dropped := Rivals.dropped.
Definition name := Rivals.name.
Definition works := DigitSight.works.
Definition times (i j:nat) := i*j.

Definition same : Path -> Path -> Prop :=
  fun f g => allN (fun d => eqN (f d) (g d))
.

Definition live : nat -> nat -> Prop :=
  fun d x => either (eqN x (w d)) (eqN x (e d))
.

Definition dies : Path -> nat -> nat -> Prop :=
  fun f d x => both (valid (plus d 1) x) (both (deny (joins (plus d 1) x))
    (allN (fun i => given (leN i d) (eqN (remN x (size i)) (f i)))))
.

Definition tie : nat -> Prop :=
  fun d => eqN (high d (w (plus d 1))) (high d (e (plus d 1)))
.

Definition apart : Panel -> nat -> Prop :=
  fun h d => someN (fun i => both (ltN i (plus d 2)) (both (checked h i)
    (deny (eqN (slot 19 i (w d)) (slot 19 i (e d))))))
.

Definition nine : Fact :=
  fun x => eqN (answer x) 9
.

Definition loss : nat -> Prop :=
  fun n => someN (fun t => both (both (leN 1 t) (ltN t 17)) (eqN (remN n 4913) (name t)))
.

Definition BaseLaw : Prop :=
  allN (fun x => iffP (valid 0 x) (both (ltN x 361) (eqN (remN x 19) 5)))
.

Definition StartLaw : Prop :=
  both (eqN (w 0) 214) (eqN (e 0) 290)
.

Definition DistinctLaw : Prop :=
  allN (fun d => deny (eqN (w d) (e d)))
.

Definition BookLaw : Prop :=
  allPaths (fun f => iffP (notebook f) (either (same f w) (same f e)))
.

Definition AnyLaw : Prop :=
  allN (fun d => someN (fun n => trial d n))
.

Definition FixedLaw : Prop :=
  allN (fun n => deny (allN (fun d => trial d n)))
.

Definition RowLaw : Prop :=
  allPaths (fun f => given (notebook f)
    (deny (someN (fun n => allN (fun d => eqN (f d) (remN n (size d)))))))
.

Definition NextLaw : Prop :=
  allN (fun d => allN (fun x => iffP (joins d x) (live d x)))
.

Definition AllLaw : Prop :=
  allN (fun d => allN (fun x => allN (fun i =>
    given (ltN x (size d)) (given (ltN i 19)
      (iffP (valid (plus d 1) (child d x i)) (joins d x))))))
.

Definition EndingsLaw : Prop :=
  allN (fun d => allN (fun y => iffP (valid (plus d 1) y)
    (someN (fun x => someN (fun i => both (live d x)
      (both (ltN i 19) (eqN (child d x i) y)))))))
.

Definition NamesLaw : Prop :=
  allN (fun d => allN (fun x => allN (fun i => allN (fun y => allN (fun j =>
    given (live d x) (given (live d y) (given (ltN i 19) (given (ltN j 19)
      (iffP (eqN (child d x i) (child d y j)) (both (eqN x y) (eqN i j)))))))))))
.

Definition LateLaw : Prop :=
  allPaths (fun f => allN (fun d => given (notebook f) (someN (fun x => dies f d x))))
.

Definition PanelLaw : Prop :=
  allPanels (fun h => allN (fun d => iffP (decides h d)
    (both (checked h (plus d 2)) (either (tie d) (apart h d)))))
.

Definition SingleLaw : Prop :=
  allN (fun d => iffP (lastOnly d) (tie d))
.

Definition OlderLaw : Prop :=
  allN (fun d => deny (oldest d))
.

Definition TwoLaw : Prop :=
  allN (fun d => twoTests d)
.

Definition DigitsLaw : Prop :=
  both (eqN (high 0 (w 1)) 14) (both (eqN (high 0 (e 1)) 2)
    (both (eqN (high 9 (w 10)) 16) (eqN (high 9 (e 10)) 16)))
.

Definition BlindLaw : Prop :=
  allN (fun n => deny (pair19 n))
.

Definition FirstLaw : Prop :=
  allN (fun n => iffP (tests 1 n) (either (eqN (remN n 17) 1) (eqN (remN n 17) 9)))
.

Definition SecondLaw : Prop :=
  allN (fun n => iffP (tests 2 n) (either (eqN (remN n 289) 52) (eqN (remN n 289) 43)))
.

Definition ThirdLaw : Prop :=
  allN (fun n => iffP (tests 3 n) (eqN (remN n 4913) 43))
.

Definition ProgressLaw : Prop :=
  both (learns (tests 1) (tests 2)) (deny (gains (tests 1) (tests 2)))
.

Definition MeaningLaw : Prop :=
  both (gains (tests 2) (tests 3)) (knows (tests 3) nine)
.

Definition OnlyLaw : Prop :=
  allN (fun d => iffP (knows (tests d) nine) (eqN d 3))
.

Definition EmptyLaw : Prop :=
  allN (fun d => given (leN 4 d) (allFacts (fun p => deny (knows (tests d) p))))
.

Definition RootsLaw : Prop :=
  allN (fun n => iffP (dropped n) (loss n))
.

Definition CopiesLaw : Prop :=
  allN (fun t => allN (fun c => given (both (leN 1 t) (ltN t 17))
    (dropped (plus (name t) (times 4913 c)))))
.

Definition RivalLaw : Prop :=
  allN (fun x => given (tests 2 x) (someN (fun n => both (tests 2 n)
    (both (deny (eqN n x)) (eqN (answer n) (answer x))))))
.

Definition OptionLaw : Prop :=
  allN (fun n => given (tests 2 n) (iffP (continuation n) (nine n)))
.

Definition ExactLaw : Prop :=
  allN (fun n => given (tests 2 n) (iffP (tests 3 n) (both (nine n) (eqN (third n) 0))))
.

Definition WireLaw : Prop :=
  allPanels (fun h => iffP (works h) (both (checked h 2)
    (either (checked h 0) (checked h 1))))
.

Theorem base_law : BaseLaw.
Proof.
  exact Children.base_case.
Qed.

Theorem start_law : StartLaw.
Proof.
  split;reflexivity.
Qed.

Theorem distinct_law : DistinctLaw.
Proof.
  exact Notebook.different.
Qed.

Theorem book_law : BookLaw.
Proof.
  exact Notebook.exactly_two.
Qed.

Theorem any_law : AnyLaw.
Proof.
  exact Notebook.finite.
Qed.

Theorem fixed_law : FixedLaw.
Proof.
  exact NoFixed.no_fixed.
Qed.

Theorem row_law : RowLaw.
Proof.
  exact NoFixed.not_one.
Qed.

Theorem next_law : NextLaw.
Proof.
  exact Children.continue.
Qed.

Theorem all_law : AllLaw.
Proof.
  intros d x i X J. unfold plus. rewrite Nat.add_1_r. exact (Children.all_children d x i X J).
Qed.

Theorem endings_law : EndingsLaw.
Proof.
  intros d y. unfold plus. rewrite Nat.add_1_r. exact (Children.choices d y).
Qed.

Theorem names_law : NamesLaw.
Proof.
  exact Children.naming.
Qed.

Theorem late_law : LateLaw.
Proof.
  intros f d H. unfold someN,dies,plus. rewrite Nat.add_1_r. exact (Children.late f d H).
Qed.

Theorem panel_law : PanelLaw.
Proof.
  intros h d. unfold tie,plus. rewrite Nat.add_1_r. exact (DigitSight.panel h d).
Qed.

Theorem single_law : SingleLaw.
Proof.
  intro d. unfold tie,plus. rewrite Nat.add_1_r. exact (Children.one_iff d).
Qed.

Theorem older_law : OlderLaw.
Proof.
  exact Children.must_see.
Qed.

Theorem two_law : TwoLaw.
Proof.
  exact Children.two_always.
Qed.

Theorem digits_law : DigitsLaw.
Proof.
  exact Children.digits.
Qed.

Theorem blind_law : BlindLaw.
Proof.
  exact ReadPair.fail19.
Qed.

Theorem first_law : FirstLaw.
Proof.
  exact ReadPair.stage1.
Qed.

Theorem second_law : SecondLaw.
Proof.
  exact ReadPair.stage2.
Qed.

Theorem third_law : ThirdLaw.
Proof.
  exact ReadPair.stage3.
Qed.

Theorem progress_law : ProgressLaw.
Proof.
  exact Rivals.two_stages.
Qed.

Theorem meaning_law : MeaningLaw.
Proof.
  exact Rivals.resolves.
Qed.

Theorem only_law : OnlyLaw.
Proof.
  exact Rivals.force.
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  intros d L H. exact (Rivals.no_vacuous d H L).
Qed.

Theorem roots_law : RootsLaw.
Proof.
  exact Rivals.dropped_iff.
Qed.

Theorem copies_law : CopiesLaw.
Proof.
  exact Rivals.retry.
Qed.

Theorem rival_law : RivalLaw.
Proof.
  exact Rivals.twin.
Qed.

Theorem option_law : OptionLaw.
Proof.
  exact Rivals.test_any.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  exact Rivals.test_exact.
Qed.

Theorem wire_law : WireLaw.
Proof.
  exact DigitSight.panel17.
Qed.

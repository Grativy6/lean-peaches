import LateQuery
noncomputable section
namespace NoNewSplit
def allN (f : Nat → Prop) := ∀ i, f i
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬p
def iffP (p q : Prop) := p ↔ q
def eqN (i j : Nat) := i=j
def leN (i j : Nat) := i≤j
def ltN (i j : Nat) := i<j
def pick (i j x y : Nat) := if i=j then x else y
def plus (i j : Nat) := i+j
def times (i j : Nat) := i*j
def sub (i j : Nat) := i-j
def scale (t : Nat) := 2^t
def rows := Window.Drift.rows
def visible := Window.Drift.visible
def sizeAt (d w N c : Nat) := (Window.Missing.support 46 w d N).card=c

def moves : Nat → Nat :=
  fun d => pick d 8 8 (pick d 9 11 (pick d 10 13 (pick d 11 11 15)))

def rest : Nat → Nat :=
  fun t => plus (plus (plus (plus (times 8 (scale (sub t 2))) (times 10 (scale (sub t 3))))
    (times 11 (scale (sub t 4)))) (times 4 (scale (sub t 5)))) (times 4 (scale (sub t 6)))

def tally : Nat → Nat → Nat :=
  fun d t => rows d (plus (sub d 1) t)

def level : Nat → Nat :=
  fun t => pick t 1 8 (pick t 2 10 (pick t 3 11 (pick t 4 4 (pick t 5 4 0))))

def silent : Nat → Prop :=
  fun d => eqN (plus (times 2 (rows d (sub d 1))) (rows d (plus d 1))) (times 3 (rows d d))

def single : Nat → Nat → Nat → Prop :=
  fun N w r => allN (fun d => allN (fun e => allN (fun t =>
    given (leN 8 d) (given (ltN d e) (iffP
      (both (eqN (tally d t) (tally e t)) (deny (visible d w N r))) (leN 12 d))))))

def MeaningLaw : Prop :=
  allN (fun d => allN (fun w => allN (fun N => allN (fun c =>
    iffP (sizeAt d w N c) (eqN (rows d w) c)))))

def ThreeLaw : Prop :=
  allN (fun d => given (leN 16 d) (silent d))

def QuietLaw : Prop :=
  allN (fun d => iffP (silent d) (either (both (leN 1 d) (leN d 4)) (leN 8 d)))

def SweepLaw : Prop :=
  allN (fun d => given (leN 8 d) (allN (fun t =>
    eqN (tally d t) (plus (times (moves d) (scale t)) (rest t)))))

def TripleLaw : Prop :=
  allN (fun d => given (leN 8 d) (both (eqN (rows d (sub d 1)) (plus (moves d) 37))
    (both (eqN (rows d d) (plus (times 2 (moves d)) 37))
      (eqN (rows d (plus d 1)) (plus (times 4 (moves d)) 37)))))

def PulseLaw : Prop :=
  allN (fun d => given (leN 8 d) (allN (fun t =>
    eqN (plus (times 2 (tally d t)) (tally d (plus t 2)))
      (plus (times 3 (tally d (plus t 1))) (level t)))))

def RepeatLaw : Prop :=
  allN (fun d => allN (fun e => allN (fun t => given (leN 8 d) (given (ltN d e)
    (iffP (eqN (tally d t) (tally e t)) (either (leN 12 d) (both (eqN d 9) (eqN e 11))))))))

def NextLaw : Prop :=
  allN (fun d => given (leN 8 d) (allN (fun t =>
    iffP (eqN (tally d t) (tally (plus d 1) t)) (leN 12 d))))

def MatchLaw : Prop :=
  allN (fun u => allN (fun v => iffP (eqN (rows 9 u) (rows 11 v))
    (either (both (leN u 5) (eqN v u)) (both (leN 7 u) (eqN v (plus u 2))))))

def EdgeLaw : Prop :=
  allN (fun w => iffP (eqN (rows 9 w) (rows 11 (plus w 2))) (leN 7 w))

def AloneLaw : Prop :=
  both (eqN (rows 9 6) 42) (allN (fun u =>
    iffP (allN (fun v => deny (eqN (rows 9 u) (rows 11 v)))) (eqN u 6)))

def TenLaw : Prop :=
  allN (fun d => allN (fun N => iffP (visible d 6 N 10) (leN d 10)))

def LossLaw : Prop :=
  allN (fun N => allN (fun r =>
    iffP (both (visible 9 6 N r) (deny (visible 11 6 N r))) (eqN r 10)))

def RepairLaw : Prop :=
  allN (fun N => single N 6 10)

def UniqueLaw : Prop :=
  allN (fun w => allN (fun N => allN (fun r => given (leN w 6)
    (iffP (single N w r) (both (eqN w 6) (eqN r 10))))))

def DemoLaw : Prop :=
  both (eqN (rows 17 16) 52) (both (eqN (rows 17 17) 67) (eqN (rows 17 18) 97))

def second : Nat → Nat → Nat → Prop :=
  fun N w r => allN (fun d => allN (fun e => allN (fun t =>
    given (leN 8 d) (given (ltN d e) (iffP
      (both (eqN (tally d t) (tally e t)) (deny (visible e w N r))) (leN 12 d))))))

def EarlierLaw : Prop :=
  allN (fun N => allN (fun w => allN (fun r => iffP (single N w r)
    (both (visible 9 w N r) (deny (visible 12 w N r))))))

def LaterLaw : Prop :=
  allN (fun N => allN (fun w => allN (fun r => iffP (second N w r)
    (both (visible 11 w N r) (deny (visible 13 w N r))))))

def FourLaw : Prop :=
  allN (fun w => allN (fun N => allN (fun r => given (leN w 10) (iffP (second N w r)
    (both (eqN w 10) (either (eqN r 293) (either (eqN r 541)
      (either (eqN r 549) (eqN r 605)))))))))

theorem meaning_law : MeaningLaw := by
  intro d w N c
  unfold sizeAt
  rw [Window.Missing.arbitrary_start]
  rfl

theorem three_law : ThreeLaw := by
  exact fun _ h => Window.Derivative.three46 h

theorem quiet_law : QuietLaw := by
  exact Window.Drift.quiet

theorem sweep_law : SweepLaw := by
  exact fun _ h t => Window.Drift.all_widths h t

theorem triple_law : TripleLaw := by
  exact Window.Drift.tri

theorem pulse_law : PulseLaw := by
  intro d h t
  have a := Window.Drift.histogram h t
  rw [Nat.add_assoc,Nat.add_assoc] at a
  exact a

theorem repeat_law : RepeatLaw := by
  exact fun _ _ t h u => Window.Drift.repeat_iff h u t

theorem next_law : NextLaw := by
  intro d h t
  change Window.Drift.rows d (d-1+t) = Window.Drift.rows (d+1) (d+1-1+t) ↔ 12≤d
  rw [Window.Drift.repeat_iff h (Nat.lt_succ_self d)]
  omega

theorem match_law : MatchLaw := by
  exact Window.Drift.match_all

theorem edge_law : EdgeLaw := by
  exact Window.Drift.edge

theorem alone_law : AloneLaw := by
  exact ⟨Window.Drift.low9 (by decide : 6<8),Window.Drift.unmatched⟩

theorem ten_law : TenLaw := by
  exact Window.Drift.ten

theorem loss_law : LossLaw := by
  exact Window.Drift.only_ten

theorem repair_law : RepairLaw := by
  exact Window.Drift.repair

theorem unique_law : UniqueLaw := by
  exact fun _ N r h => Window.Drift.unique_guard N r h

theorem demo_law : DemoLaw := by
  exact Window.Drift.tri 17 (by decide)

theorem earlier_law : EarlierLaw := by
  exact Window.Drift.earlier

theorem later_law : LaterLaw := by
  exact Window.Drift.later_test

theorem four_law : FourLaw := by
  exact fun _ N r h => Window.Drift.exact_late N r h

end NoNewSplit

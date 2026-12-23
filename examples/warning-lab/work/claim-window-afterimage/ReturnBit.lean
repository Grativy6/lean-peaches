import SpillAudit
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {k b y : ℕ} {tree : Tree}

def seen (k b : ℕ) := (states k b 0).card

def question (b : ℕ) := decide (b%4=1 ∨ b%4=2)

/-- The public count suffices on the constant tail. Search only the shorter prefix. -/
def readDepth (xs : List ℕ) (n : ℕ) (f : Bool) :=
  ((List.range xs.length).find? fun i =>
      decide (n=xs[i]?.getD 0 ∧ question i=f)).getD xs.length

variable {xs : List ℕ}

def ready (k : ℕ) (tree : Tree) (xs : List ℕ) : Bool :=
  decide (readDepth xs (finalCount k tree 0) false=start tree ∧
          readDepth xs (finalCount k tree 0) true=start tree) &&
  (List.range (start tree)).all fun i =>
    decide (tally k i tree 0 0=xs[i]?.getD 0 ∧
      readDepth xs (xs[i]?.getD 0) (question i)=i)

theorem remembered (V : Valid k tree 0 0) (ok : ready k tree xs=true) (b : ℕ) :
    readDepth xs (seen k b) (question b)=min b (start tree) := by
  rw [seen,table V (dvd_zero _)]
  rw [ready,Bool.and_eq_true] at ok
  obtain ⟨last,early⟩ := ok
  by_cases short : b<start tree
  · have h := of_decide_eq_true ((List.all_eq_true.mp early) _ (List.mem_range.mpr short))
    rw [min_eq_left short.le,h.1];exact h.2
  rw [late_formula tree (by omega),min_eq_right (by omega)]
  cases question b
  · exact (of_decide_eq_true last).1
  · exact (of_decide_eq_true last).2

def adequate (k : ℕ) (f : ℕ → Bool) :=
  ∃ read : ℕ → Bool → ℕ → ℕ, ∀ b j, read (seen k b) (f b) j=seen k (b+j)

theorem resume (V : Valid k tree 0 0) (ok : ready k tree xs=true) :
    adequate k question := by
  refine ⟨fun n f j => tally k (readDepth xs n f+j) tree 0 0,?_⟩
  intro b j
  dsimp only
  rw [remembered V ok,seen,table V (dvd_zero _)]
  rcases le_total b (start tree) with le|le
  · rw [min_eq_left le]
  rw [min_eq_right le,late_formula tree (by omega),late_formula tree (by omega)]

def works (f : ℕ → Bool) := ∀ k : ℕ, k=14 ∨ k=29 ∨ k=46 ∨ k=27 ∨ k=91 ∨ k=123 →
    adequate k f

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false

theorem ready14 : ready 14 tree14 [8,14,24,32,44,52,76,76,92,92,124,124]=true := by decide +kernel
theorem ready29 : ready 29 tree29 [16,30,56,96,140,188,228,260,340,340,372,372,436,436,564,564,820,820,1332,1332]=true := by decide +kernel
theorem ready46 : ready 46 tree46 [32,60,108,176,272,376,488,648,776,968,1096,968]=true := by decide +kernel
theorem ready27 : ready 27 tree27 [16,30,52,84,116,180,260,388,420,548,868,1252,1764,1764,2788,2788,4836]=true := by decide +kernel
theorem ready91 : ready 91 tree91 [64,124,228,400,656,1040,1488,2256,2896,4176,5456,6992,9040,15184,23376,23376,31568]=true := by decide +kernel
theorem ready123 : ready 123 tree123 [64,126,244,468,852,1380,1956,2980,4132,6180,7460,9508,13092,21284,29476,37668,45860]=true := by decide +kernel

theorem one_bit : works question := by
  intro k h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact resume verified14 ready14
  · exact resume verified29 ready29
  · exact resume verified46 ready46
  · exact resume verified27 ready27
  · exact resume verified91 ready91
  · exact resume verified123 ready123

theorem adequate.must {f : ℕ → Bool} (ok : adequate k f)
    {x y : ℕ} (same : seen k x=seen k y) (apart : seen k (x+1)≠seen k (y+1)) :
    f x≠f y := by
  obtain ⟨read,R⟩ := ok
  intro eq
  apply apart
  rw [←R,←R,same,eq]

theorem collision46 :
    seen 46 9=968 ∧ seen 46 11=968 ∧ seen 46 10=1096 ∧ seen 46 12=1224 := by
  simp only [seen,table verified46 (dvd_zero _)]
  decide +kernel

theorem constraints {f : ℕ → Bool} (w : works f) :
    f 6≠f 7 ∧ f 8≠f 9 ∧ f 10≠f 11 ∧ f 9≠f 11 := by
  have H := w 14 (by decide)
  have H' := w 46 (by decide)
  have e : seen 46 (9+1)≠seen 46 (11+1) := by
    change seen 46 10≠seen 46 12
    rw [collision46.2.2.1,collision46.2.2.2];decide
  refine ⟨H.must ?_ ?_,H.must ?_ ?_,H.must ?_ ?_,
    H'.must (collision46.1.trans collision46.2.1.symm) e⟩
  all_goals simp only [seen,table verified14 (dvd_zero _)];decide +kernel

end Window.Spill

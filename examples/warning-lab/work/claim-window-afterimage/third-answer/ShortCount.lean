import ReturnAudit
noncomputable section
namespace Window.Spill
open Window.Block Window.High Window.OddSurvey Window.Samples Window.Addresses Window.K Window.Warning Window.Census Window.Cover Finset

variable {k m b a r : ℕ}

/-- Stop after a finite number of splits, using the previously checked local
    shortcut wherever possible. At the last row take the exact reading. -/
def scan (k m b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,r => if (along r k).2%2^b=0 then 1 else 0
  | f+1,a,r =>
    match Census.check k m a r b 0 with
    | some c => c
    | none => scan k m b f (a+1) r + scan k m b f (a+1) (r+stride m a)

theorem scan_ok (hi : k<2*2^m) (f : ℕ) (eq : a+f=b) :
    scan k m b f a r=Census.count k m a r b 0 := by
  induction f generalizing a r with
  | zero =>
    have eb : b-a=0 := by omega
    simp [scan,Census.count,yes,eb,along_exact]
  | succ f ih =>
    rw [scan]
    split
    · next ok =>
      exact (certified (f:=0) (a:=a) (r:=r) (B:=b) (y:=0) hi (by omega)
        (by rw [Census.tree];exact ok) _ _ le_rfl (Nat.ModEq.refl _)).symm
    · rw [Census.divide _ _ _ _ _ _ (by omega),ih (by omega),ih (by omega)]

def short (k b : ℕ) := ∑ i∈range (2^k.log2), scan k k.log2 b b 0 i

theorem short_ok (k b : ℕ) : seen k b=short k b := by
  rw [seen,as_rows,census,short]
  apply sum_congr rfl
  intro i _
  have hi := Nat.lt_log2_self (n:=k)
  rw [Nat.pow_succ'] at hi
  exact (scan_ok hi _ (zero_add b)).symm

def prefix11 : List ℕ := [8,14,20,28,40,56,96,128,144,240,240,368,368,624,624,1136]

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
theorem prefix_ok :
    (List.range 16).all (fun i => decide (short 11 i=prefix11[i]?.getD 0))=true := by
  decide +kernel

def eleven : Finset ℕ := [0,4,10,74,6,1,5,3,23,279,15].toFinset

theorem eleven_valid : Meter 11 5 8 eleven := by
  refine ⟨by decide,by unfold HasDepth;decide,by decide,by decide +kernel,
    by decide +kernel,?_⟩
  have e : ∀ i∈eleven, clears i 11 (2^(rent eleven i+radius eleven i-8)) := by
    decide +kernel
  exact fun i hi => (clears_iff ..).mp (e i hi)

theorem tail11 (b : ℕ) (h : 16≤b) : seen 11 b=2160 := by
  have ok : stopAt eleven 8=16 ∧ volume eleven 5=2160 := by decide +kernel
  rw [seen,←ok.2,eleven_valid.exact_start (dvd_zero _),ok.1];exact h

end Window.Spill

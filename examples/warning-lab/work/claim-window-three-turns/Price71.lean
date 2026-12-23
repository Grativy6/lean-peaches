import ThreeReadings
import EarlierCap
import AllNineteen
noncomputable section
namespace Window.Three
open Window.K Window.Warning Window.Exponents Window.Prefix Finset

open Window.Hundred
set_option exponentiation.threshold 32768
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
variable {k Q m N d j i q a b t r L x y : ℕ}
variable {S : Finset ℕ}

theorem earlier : Forces 9857 initialPeriod := up10

theorem one_left (good : Fits 11502 16 n b) :
    original (b%nextPeriod) ∨ b%nextPeriod=extra := by
  have old := earlier (fits_mono good (by decide))
  have read := panels (m:=nextPeriod) verified (by decide +kernel) (by decide +kernel) good
  simpa only [List.mem_singleton] using
    candidates (test:=allSee previousTests) (f:=71)
      (by decide) (by decide) constants.2.2.1.symm old read first_filter

theorem unlimited : Returns 11502 16 nextPeriod extra :=
  recovered (m:=initialPeriod) (r:=16) (i:=18) (by decide : Nat.Prime 71)
    (by decide) (.inl le_rfl) (by decide) (by decide) (by decide) relevant cycles

theorem exactly_nineteen : nineteen 11502 nextPeriod extra :=
  all_labels (by decide) unlimited fun _ _ h => one_left h

theorem before_cut : ¬Forces 11502 nextPeriod :=
  Window.Prefix.missing unlimited (by unfold original;decide)

theorem after_cut : Forces 11503 nextPeriod := by
  intro n b good
  rcases one_left (fits_mono good (by decide)) with keep|out
  · exact keep
  exact (no_continuation out n (good (by norm_num : Nat.Prime 11503) (by decide) le_rfl)).elim

theorem exactly_eighteen : Returns 11503 16 nextPeriod r ↔ original r :=
  eighteen (by decide) after_cut

theorem price71 : Forces Q nextPeriod ↔ 11503≤Q := price (q:=11502) after_cut before_cut

theorem least_prime_limit : IsLeast {Q | Forces Q nextPeriod} 11503 :=
  ⟨after_cut,fun _ => price71.mp⟩

/-- Both sides use an actual sum and a single pair throughout the prefix. -/
theorem explicit_cutoff (Q : ℕ) :
    (∀ n b : ℕ, (∀ q : ℕ, q.Prime → 16<q → q≤Q →
        (∑ j ∈ range 17, n.choose j)%q=2^b%q) →
        b%Nat.lcmUpto 71 ≤ 16 ∨ b%Nat.lcmUpto 71 = 32) ↔ 11503≤Q := by
  rw [constants.2.1,←price71]
  constructor
  · intro h n b pass
    exact h n b fun q p lo hi => by
      rw [←show ways n 16 = ∑ j ∈ range 17, n.choose j from Window.Center.standard_count _ _]
      exact pass p lo hi
  intro h n b pass
  apply h (n:=n) (b:=b)
  intro q p lo hi
  rw [Window.Center.standard_count]
  exact pass q p lo hi

theorem width_label (hit : Extra n 16) :
    let b := width (size n 16 false)
    (b%Nat.lcmUpto 71≤16 ∨ b%Nat.lcmUpto 71=32) ∧ width (size n 16 true)=b+1 := by
  obtain ⟨_,b,e⟩ := (power_iff ..).mp hit
  refine ⟨?_,hit⟩
  rw [width_eq e,constants.2.1]
  exact after_cut (actual_fits _ e)

def level73 : ℕ := 410555180440430163438262940577600
def level79 : ℕ := 32433859254793982911622772305630400
def level81 : ℕ := 97301577764381948734868316916891200

theorem through73 : Forces 11503 level73 :=
  via after_cut (panel_step (f:=73) (by decide) (by decide) (by decide) set12
    (by decide +kernel) (by decide +kernel) paid12)
theorem through79 : Forces 11503 level79 :=
  via through73 (panel_step (f:=79) (by decide) (by decide) (by decide) set13
    (by decide +kernel) (by decide +kernel) paid13)
theorem through81 : Forces 11503 level81 :=
  via through79 (panel_step (f:=3) (by decide) (by decide) (by decide) set14
    (by decide +kernel) (by decide +kernel) paid14)

theorem all_twelve (lo : 71 ≤ i) (hi : i ≤ 82) :
    Forces Q (Nat.lcmUpto i) ↔ 11503≤Q := by
  have rangeCheck : ∀ t∈List.range 83, 71 ≤ t →
      nextPeriod∣Nat.lcmUpto t ∧ Nat.lcmUpto t∣level81 ∧ 32<Nat.lcmUpto t := by
    decide +kernel
  obtain ⟨l,r,gt⟩ := rangeCheck _ (List.mem_range.mpr (by omega)) lo
  exact ⟨fun h => price71.mp (smaller h (by decide) l),
    fun ge => upper (smaller through81 gt r) ge⟩

end Window.Three

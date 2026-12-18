import EightReadings
import GeometricParity

/-!
# The eighth measurement

Use the Porch's seven probes with six additional pairs on A. Compare
A + 7B with 3C + 5D for the last one. All sixteen endpoints belong to a
single report with eight pairs. Even the two checks are actual distances.
-/

noncomputable section
open Finset HiddenSimplex
open GeometricParity (Probe Table Allocation seven measure row measurement_sq)
namespace EightReadings

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def park : Allocation := ![6,0,0,0]

noncomputable def extra (z : Fin 4 → ℤ) : Probe :=
  ⟨z, ![1,7,0,0], ![0,0,3,5], by decide⟩

noncomputable def eight (z : Fin 4 → ℤ) : Fin 8 → Probe :=
  let p := seven z park
  ![p 0, p 1, p 2, p 3, p 4, p 5, p 6, extra z]

theorem retains_seven (z : Fin 4 → ℤ) (i : Fin 7) :
    eight z i.castSucc = seven z park i := by
  fin_cases i <;> rfl

theorem one_report (z : Fin 4 → ℤ) (i : Fin 8) :
    (eight z i).z = z ∧ (∑ j, (eight z i).a j) = 8 ∧ (∑ j, (eight z i).b j) = 8 := by
  suffices h : (eight z i).z = z ∧ (∑ j, (eight z i).a j) = 8 from
    ⟨h.1,h.2,(eight z i).same.symm.trans h.2⟩
  cases i using Fin.lastCases with
  | last => exact ⟨rfl, show ∑ j, (![1,7,0,0] : Allocation) j = 8 by decide⟩
  | cast j =>
    rw [retains_seven]
    have h : (∑ k, park k) = 6 := by decide
    simpa only [h, Nat.reduceAdd] using GeometricParity.one_report z park j

theorem seventeen (z : Fin 4 → ℤ) (hz : Diagonal.visible z = 1) (i : Fin 8) :
    Diagonal.size (Diagonal.restore z (eight z i).a) = 17 ∧
    Diagonal.size (Diagonal.restore z (eight z i).b) = 17 := by
  obtain ⟨_,ha,hb⟩ := one_report z i
  rw [Diagonal.size_restore, Diagonal.size_restore, ha, hb, hz]
  decide

theorem eighth_row (z : Fin 4 → ℤ) (x : Table) : row (extra z) x = second x := by
  simp [row, extra, second]
  ring

theorem extend (x : Table) (i : Fin 7) :
    encode x i.castSucc = GeometricParity.encode x i := by
  fin_cases i <;> simp [encode, first, GeometricParity.encode]
  ring

theorem eight_rows (z : Fin 4 → ℤ) (x : Table) (i : Fin 8) :
    row (eight z i) x = encode x i := by
  cases i using Fin.lastCases with
  | last => exact eighth_row z x
  | cast j => rw [retains_seven, GeometricParity.seven_rows, extend]

noncomputable def send {n : ℕ} (plan : Fin n → Probe) (p : Mark 4 → E) : Fin n → ℝ :=
  fun i => measure (plan i) p

theorem geometric (z : Fin 4 → ℤ) (p : Mark 4 → E) (i : Fin 8) :
    send (eight z) p i ^ 2 = encode (GeometricParity.edges p) i := by
  rw [send, measurement_sq, eight_rows]

/-- True ordinary distances are nonnegative. Map a negative replacement
to an impossible square so a sign flip cannot disappear on squaring. -/
noncomputable def pack (y : Packet) : Packet :=
  fun i => if y i < 0 then -1 else y i ^ 2

theorem pack_eq (z : Fin 4 → ℤ) (p : Mark 4 → E) (y : Packet) (i : Fin 8) :
    pack y i = encode (GeometricParity.edges p) i ↔ y i = send (eight z) p i := by
  have nn : 0 ≤ send (eight z) p i := dist_nonneg
  rw [← geometric z p, pack]
  split_ifs with h
  · constructor
    · intro e
      linarith [sq_nonneg (send (eight z) p i)]
    · intro e
      linarith
  · exact sq_eq_sq₀ (le_of_not_gt h) nn

noncomputable def answer (y : Packet) (probe : Probe) : ℝ :=
  Real.sqrt (row probe (decode (pack y)))

/-- The corrector and locator are functions only of the received packet.
The proof uses the error bound. It does not feed the slot to the decoder. -/
theorem ordinary (z : Fin 4 → ℤ) (p : Mark 4 → E) (y : Packet) (i : Fin 8)
    (h : ∀ j, j ≠ i → y j = send (eight z) p j) :
    locate (pack y) = (if y i = send (eight z) p i then .clean else .bad i) ∧
    (∀ j, Real.sqrt (repair (pack y) j) = send (eight z) p j) ∧
    (∀ w : Probe, answer y w = measure w p) := by
  obtain ⟨fix,table,found⟩ := correct (GeometricParity.edges p) (pack y) i
    (fun j hj => (pack_eq z p y j).mpr (h j hj))
  simp only [pack_eq z p y i] at found
  refine ⟨found, ?_, ?_⟩
  · intro j
    rw [fix, ← geometric z p, Real.sqrt_sq (show 0 ≤ send _ _ _ from dist_nonneg)]
  · intro w
    rw [answer, table, ← measurement_sq, Real.sqrt_sq (show 0 ≤ measure _ _ from dist_nonneg)]

end EightReadings

import EightMinimum
import OneLie

/-!
# Which question was asked?
False selects the Porch's longer design. True selects the Dust design.
Keep the original eight ordinary distances. Only the last comparison varies.
The proofs below use both original decoders.
-/

noncomputable section
open Finset HistorySimplex HiddenSimplex
open GeometricParity (Table Probe Allocation measure edges)
open EightReadings (Packet Near send)
namespace WhichQuestion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def filler : Allocation := ![4,0,0,0]

noncomputable def plan (z : Fin 4 → ℤ) (b : Bool) : Fin 8 → Probe :=
  if b then EightReadings.eight z else OneLie.eight z filler

noncomputable def original (z : Fin 4 → ℤ) (b : Bool) (p : Mark 4 → E) : Packet :=
  send (plan z b) p

theorem first_seven (z : Fin 4 → ℤ) (b : Bool) (i : Fin 7) :
    plan z b i.castSucc = GeometricParity.seven z EightReadings.park i := by
  cases b
  · change OneLie.eight z filler i.castSucc = _
    rw [OneLie.eight, Fin.snoc_castSucc]
    have h : OneLie.park filler = EightReadings.park := by
      funext j
      fin_cases j <;> rfl
    rw [h]
  · exact EightReadings.retains_seven z i

theorem switches_only_last (z : Fin 4 → ℤ) (a b : Bool) (p : Mark 4 → E)
    (i : Fin 8) (hi : i ≠ 7) :
    original z a p i = original z b p i := by
  cases i using Fin.lastCases with
  | last => exact (hi rfl).elim
  | cast j =>
    change measure (plan z a j.castSucc) p = measure (plan z b j.castSucc) p
    rw [first_seven, first_seven]

noncomputable def answer (b : Bool) (y : Packet) : Probe → ℝ :=
  if b then EightReadings.answer y else OneLie.answer y

theorem answer_correct (z : Fin 4 → ℤ) (b : Bool) (p : Mark 4 → E)
    (y : Packet) (h : Near y (original z b p)) (w : Probe) :
    answer b y w = measure w p := by
  cases b
  · exact OneLie.answer_correct z filler p y h w
  · by_cases bad : ∃ i, y i ≠ original z true p i
    · obtain ⟨i,hi⟩ := bad
      have rest (j : Fin 8) (hj : j ≠ i) : y j = original z true p j := by
        by_contra e
        exact hj (h j i e hi)
      exact (EightReadings.ordinary z p y i rest).2.2 w
    · exact (EightReadings.ordinary z p y 0
        (fun j _ => by by_contra e; exact bad ⟨j,e⟩)).2.2 w

noncomputable def restorePacket (z : Fin 4 → ℤ) (b : Bool) (y : Packet) : Packet :=
  fun i => answer b y (plan z b i)

/-- A protected selector suffices, including for error localization. -/
theorem protected_bit (z : Fin 4 → ℤ) (b : Bool) (p : Mark 4 → E)
    (y : Packet) (h : Near y (original z b p)) :
    restorePacket z b y = original z b p ∧
    (∀ i, y i ≠ restorePacket z b y i ↔ y i ≠ original z b p i) ∧
    ∀ w, answer b y w = measure w p := by
  have eq : restorePacket z b y = original z b p :=
    funext fun i => answer_correct z b p y h (plan z b i)
  exact ⟨eq, fun i => by rw [eq], answer_correct z b p y h⟩

/-- A clean packet from either sender is within one substitution of the
other sender's packet for the same geometry. -/
theorem cross_near (z : Fin 4 → ℤ) (a b : Bool) (p : Mark 4 → E) :
    Near (original z a p) (original z b p) := by
  have last (i : Fin 8) (h : original z a p i ≠ original z b p i) : i = 7 :=
    Classical.byContradiction fun hi => h (switches_only_last z a b p i hi)
  exact fun i j hi hj => (last i hi).trans (last j hj).symm

/-- Both decoders give the same geometry on clean input. They can still
replace the last value by the answer to another question. -/
theorem cross_decode (z : Fin 4 → ℤ) (a b : Bool) (p : Mark 4 → E) :
    restorePacket z b (original z a p) = original z b p ∧
    ∀ w, answer b (original z a p) w = measure w p := by
  have h := protected_bit z b p _ (cross_near z a b p)
  exact ⟨h.1,h.2.2⟩

noncomputable def first_six (y : Packet) : Table :=
  fun i => (y i.castSucc.castSucc)^2

theorem read_table (z : Fin 4 → ℤ) (b : Bool) (p : Mark 4 → E) :
    first_six (original z b p) = edges p := by
  funext i
  change measure (plan z b i.castSucc.castSucc) p ^ 2 = _
  rw [first_seven, GeometricParity.geometric_check]
  fin_cases i <;> rfl

noncomputable def interpret (z : Fin 4 → ℤ) (b : Bool) (y : Packet) : Table :=
  first_six (restorePacket z b y)

theorem interpret_correct (z : Fin 4 → ℤ) (b : Bool) (p : Mark 4 → E)
    (y : Packet) (h : Near y (original z b p)) :
    interpret z b y = edges p := by
  rw [interpret, (protected_bit z b p y h).1, read_table]

/-- The two actual codewords from the Porch and Dust. -/
noncomputable def squares (b : Bool) (x : Table) : Packet :=
  if b then EightReadings.encode x else OneLie.word x

noncomputable def roots (v : Packet) : Packet := fun i => Real.sqrt (v i)

theorem packet_sq (z : Fin 4 → ℤ) (b : Bool) (p : Mark 4 → E) (i : Fin 8) :
    original z b p i ^ 2 = squares b (edges p) i := by
  cases b
  · exact OneLie.eight_rows z filler p i
  · exact EightReadings.geometric z p i

theorem actual (z : Fin 4 → ℤ) (b : Bool) (p : Mark 4 → E) :
    original z b p = roots (squares b (edges p)) := by
  funext i
  have pos : 0 ≤ original z b p i := dist_nonneg
  exact (Real.sqrt_sq pos).symm.trans (congrArg Real.sqrt (packet_sq z b p i))

end WhichQuestion

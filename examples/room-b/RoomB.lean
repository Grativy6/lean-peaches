import Unfixed
import Chain

/- Entry points for the ordinary observer. Use actual histories
   and an unspecified report date, then optimize over populations.
   The port has no special initial record or arithmetic predicate. -/
noncomputable section
namespace RoomB
open GapWord Pattern Flow Hidden Earned TruePair
variable {w : Rates} {N D B : ℕ} {μ : Tree}

def minimum (w : Rates) (N D : ℕ) :=
  paidReport w N D ∧ ∀ v E, paidReport v N E → D≤E

theorem bridge : minimum w N D ↔ optimal w 0 N D := by
  simp only [minimum,optimal,TruePair.equivalent]

theorem exists_minimum (N : ℕ) : ∃ w D, minimum w N D := by
  obtain ⟨w,h⟩ := attained 0 N
  exact ⟨w,_,bridge.mpr h⟩

theorem result (m : minimum w N D) :
    D=4*2^N+1 ∧ (∀ K, stops w K ↔ K=N+3) ∧
    Stationary.sameTable w (IntegerLaw.rates D) ∧
    (∀ μ, Shows μ w → history μ (List.replicate N false) 3) := by
  have a := bridge.mp m
  refine ⟨(original a).1,fun _ => last_iff a,Capacity.implementation a,fun μ h => ?_⟩
  rw [only,quiet_pair h a.1.1,quiet_pair h a.1.1]
  exact ⟨(final_change a).2.1,(final_change a).2.1⟩

def budget (μ : Tree) (N B : ℕ) :=
  ∃ (S : Type) (fs : Fintype S) (m : Device.Box S),
    @Fintype.card S fs ≤ B ∧ Fresh.drives m μ N

/-- The controller restarts on every past and sees new signs
    together with the current clocks. If the observed pasts are
    covered and cases remain whole, the controller has no freedom
    to redistribute the hidden tree, regardless of state count. -/
theorem reset_budget (m : minimum w N D) (h : Shows μ w)
    (cover : Coverage.full μ N) (c : Hidden.counted μ (N+3) D) :
    budget μ N B ↔ μ=weight w ∧ 4≤B := by
  have a := bridge.mp m
  constructor
  · rintro ⟨S,fs,box,small,g⟩
    have t := (Reset.criterion h a).mp ⟨S,box,g⟩
    have same := (Coverage.all_iff h a t c).mpr cover
    rw [same] at g
    exact ⟨same,(Device.needed a (m:=box) g).trans small⟩
  rintro ⟨rfl,b⟩
  exact ⟨Fin 4,inferInstance,Realize.box 0,by simpa using b,Realize.implement a⟩

/-- A fixed binary choice per history at the second fork can
    separate any designated mixed past at the dyadic record sizes.
    No single allocation with the first step intact can wipe out
    all pasts at even one fixed count. -/
theorem quantifiers (m : minimum w N D) (pos : 0<N) :
    ((∀ p : Word, p.length=N → (Dyadic.protectedPair w N D p ↔
      changes p=0 ∨ changes p=N)) ↔ ∃ k : ℕ, N=2^k) ∧
    (∀ μ, Shows μ w → (∀ p : Word, p.length=N+1 → μ p=weight w p) →
      ∀ f, f≤N → Together.seen μ N f) := by
  have a := bridge.mp m
  exact ⟨Dyadic.sharp a pos,fun _ h old _ l => Together.at_every_count a h old l⟩

end RoomB

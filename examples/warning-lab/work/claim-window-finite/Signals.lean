import LastHit

noncomputable section
namespace Window.FiniteHits
open Window.Warning Window.Warning.Lift Window.K

-- Separate task. At row n the receiver must answer every future warning
-- question, including the one at n itself. The absolute row is private.
def Signal (k n t : ℕ) := Extra (n+t) k

def Last (k N : ℕ) := Extra N k ∧ ∀ n, Extra n k → n≤N

theorem last_exists (k : ℕ) : (∃ N, Last k N) ↔ 2≤k := last_iff k

theorem late {k N : ℕ} (h : Last k N) {n : ℕ} (gt : N<n) (t : ℕ) :
    ¬ Signal k n t := fun hit => (h.2 _ hit).not_gt (by omega)

theorem separate {k N : ℕ} (h : Last k N) {x y : ℕ} (early : x ≤ N) (order : x<y) :
    Signal k x ≠ Signal k y := by
  intro eq
  have hit : Signal k x (N-x) := by rw [Signal,Nat.add_sub_of_le early];exact h.1
  rw [eq] at hit
  have := h.2 _ hit
  omega

theorem same_signal {k N : ℕ} (h : Last k N) (x y : ℕ) :
    Signal k x = Signal k y ↔ x=y ∨ (N<x ∧ N<y) := by
  constructor
  · intro eq
    by_contra! ne
    rcases lt_or_gt_of_ne ne.1 with lt | gt
    · exact separate h (by omega) lt eq
    · exact separate h (by omega) gt eq.symm
  · rintro (rfl | ⟨a,b⟩)
    · rfl
    funext t
    exact propext (iff_of_false (late h a t) (late h b t))

-- k=1 has no last hit. In fact every starting row has a distinct signal.
theorem singles {x y : ℕ} (lt : x<y) : Signal 1 x ≠ Signal 1 y := by
  let i := y+2
  have big : y<2^i := by have := Nat.lt_two_pow_self (n:=i);unfold i at *;omega
  intro eq
  have hx : Signal 1 x (2^i-1-x) := (one_iff _).mpr ⟨i,by unfold i;omega,by omega⟩
  rw [eq] at hx
  obtain ⟨j,_,e⟩ := (one_iff _).mp hx
  have more : i<j := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j from more)
  rw [pow_succ] at bound
  omega

def Meter {α : Type} (see : ℕ → α) (D : ℕ) :=
  ∀ x y : ℕ, see x=see y ↔ x%D=y%D

def periodSize (k b : ℕ) := if b=0 then 1 else 2^(k.log2+b)

theorem period_pos (k b : ℕ) : 0 < periodSize k b := by
  unfold periodSize
  split <;> positivity

theorem trace_meter {k : ℕ} (pk : 0<k) (b : ℕ) :
    Meter (Trace k b) (periodSize k b) := by
  intro x y
  cases b with
  | zero =>
    have same : Trace k 0 x=Trace k 0 y := by funext t;simp [Trace,Nat.mod_one]
    exact iff_of_true same (by simp [periodSize,Nat.mod_one])
  | succ b =>
    have hi : k < 2*2^k.log2 := by rw [←pow_succ'];exact Nat.lt_log2_self
    exact trace_iff _ k b x y (Nat.log2_self_le pk.ne') hi

-- Every actual hit has arbitrarily late indistinguishable non-hits, even
-- when the receiver sees the entire infinite low-bit trace.
theorem repeats {k n : ℕ} (hk : 2≤k) (hit : Extra n k) (b L : ℕ) :
    ∃ y≥L, n<y ∧ Trace k b n=Trace k b y ∧ (∀ t, ¬ Signal k y t) := by
  obtain ⟨N,h⟩ := (last_exists k).mpr hk
  let D := periodSize k b
  have pay := Nat.le_mul_of_pos_left (N+1+L) (period_pos k b)
  have nh := h.2 _ hit
  refine ⟨n+D*(N+1+L),by unfold D;omega,by unfold D;omega,?_,?_⟩
  · exact (trace_meter (by omega : 0<k) b _ _).mpr (Nat.add_mul_mod_self_left _ _ _).symm
  · exact late h (by unfold D;omega)

end Window.FiniteHits

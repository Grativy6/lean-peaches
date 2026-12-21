import Flow

noncomputable section
namespace Settlement
open Pattern Flow Finset

/-- Last change at j, including j=0 for the quiet message.
    Before j the earlier gaps are fair. At j all weight moves.
    From then on it stays on that row. -/
def stop (j : ℕ) : Rates := fun n r =>
  if n<j then fair n else if r=j then (size j:ℝ)⁻¹ else 0

theorem legal (j : ℕ) : Law (stop j) := by
  refine ⟨?_,?_,(transport _).mpr ?_⟩
  · cases j <;> simp [stop,fair,size]
  · intro n r _
    have e := pos n
    have p := size_pos j
    unfold stop
    split_ifs <;> positivity
  intro n r l
  rcases lt_trichotomy (n+1) j with p|p|p
  · simp only [stop,ite_eq_left p,ite_eq_left (show n<j by omega)]
    exact (half n).symm
  · subst j
    simp [stop,show r ≠ n+1 by omega,fair,size]
  simp [stop,show ¬n<j by omega,show ¬n+1<j by omega,show n+1≠j by omega]

def distribution (N : ℕ) (a : ℕ → ℝ) :=
  (∀ r, r≤N → 0≤a r) ∧ (∑ r ∈ range (N+1), a r)=1

def mixture (N : ℕ) (a : ℕ → ℝ) : Rates := fun n r =>
  ∑ j ∈ range (N+1), a j * stop j n r

theorem extends_law {N} {a} (d : distribution N a) : Law (mixture N a) := by
  refine ⟨?_,?_,(transport _).mpr ?_⟩
  · unfold mixture
    simpa only [fun j => (legal j).start,mul_one] using d.2
  · intro n r l
    exact sum_nonneg (fun j p => mul_nonneg
      (d.1 _ (Nat.le_of_lt_succ (mem_range.mp p))) ((legal j).nonneg n r l))
  intro n r l
  unfold mixture
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [Flow.split (legal j) _ _ l,mul_add]

theorem realizes {N} (a : ℕ → ℝ) {r} (l : r≤N) :
    (size r:ℝ)*mixture N a N r=a r := by
  unfold mixture
  rw [sum_eq_single_of_mem r (mem_range.mpr (Nat.lt_succ_of_le l))]
  · have p := size_pos r
    rw [stop,ite_eq_right (not_lt.mpr l),ite_eq_left rfl]
    field_simp
  intro j v ne
  have b := mem_range.mp v
  simp [stop,Ne.symm ne,show ¬N<j by omega]

def observe (w : Rates) (N r : ℕ) := (size r:ℝ)*w N r

theorem admissible {w} (h : Law w) (N) : distribution N (observe w N) :=
  ⟨fun r l => mul_nonneg (size_pos r).le (h.nonneg _ _ l),total_one h N⟩

/-- Any probability vector on the N+1 last-change rows occurs.
    Conservation holds for every future time as well. -/
theorem arbitrary (N : ℕ) (a : ℕ → ℝ) :
    distribution N a ↔ ∃ w, Law w ∧ ∀ r, r≤N → observe w N r = a r := by
  constructor
  · intro d
    exact ⟨mixture N a,extends_law d,fun _ l => realizes a l⟩
  rintro ⟨w,h,g⟩
  have d := admissible h N
  refine ⟨fun r p => (g r p) ▸ d.1 r p,?_⟩
  exact (sum_congr rfl (fun i v =>
    (g i (Nat.le_of_lt_succ (mem_range.mp v))).symm)).trans d.2

/-- Knowing the row totals now fixes the entire earlier ledger. -/
theorem previous {v w : Rates} (p : Law v) (q : Law w) (N)
    (same : ∀ r, r≤N → v N r=w N r) :
    ∀ m, m≤N → ∀ r, r≤m → v m r=w m r := by
  induction N with
  | zero =>
    intro m l r u
    have h : m=0 := by omega
    subst m
    exact same r u
  | succ N ih =>
    intro m l r u
    by_cases eq : m=N+1
    · subst m
      exact same r u
    apply ih _ m (by omega) r u
    intro i g
    rw [Flow.split p N i g,Flow.split q N i g,same i (by omega),same _ le_rfl]

theorem reconstruction {w} (h : Law w) (N) :
    ∀ m, m≤N → ∀ r, r≤m → mixture N (observe w N) m r=w m r := by
  apply previous (extends_law (admissible h N)) h
  intro r l
  exact mul_left_cancel₀ (ne_of_gt (size_pos r)) (realizes (observe w N) l)

end Settlement

import QuietShare

/- History weights are per hold/change pattern. At the horizon N
   a continuation must agree on every earlier reading as well. -/
noncomputable section
namespace Reserve
open Pattern Flow Settlement FollowUp Moving Finset

def same (w v : Rates) (N : ℕ) :=
  Law v ∧ ∀ t, t ≤ N → ∀ r, r ≤ t → v t r = w t r

def positive (w : Rates) := ∀ n r, r ≤ n → 0 < w n r

def available (w : Rates) (N : ℕ) (c : ℝ) :=
  0 ≤ c ∧ ∀ r, r ≤ N → c ≤ w N r

def light (w : Rates) (N j : ℕ) :=
  j ≤ N ∧ ∀ r, r ≤ N → w N j ≤ w N r

variable {N j : ℕ} {w v : Rates} {c : ℝ}

theorem light_exists (w : Rates) (N : ℕ) : ∃ j, light w N j := by
  obtain ⟨j,p,h⟩ := exists_min_image (range (N+1)) (w N)
    ⟨0,mem_range.mpr (by omega)⟩
  exact ⟨j,Nat.le_of_lt_succ (mem_range.mp p),fun r l => h r
    (mem_range.mpr (Nat.lt_succ_of_le l))⟩

theorem can_release (h : Law w) (m : light w N j) :
    available w N (w N j) := ⟨h.nonneg _ _ m.1,m.2⟩

/-- Every continuation takes the same amount c from each old pattern. -/
theorem withdraw (g : same w v N) {H} (l : N ≤ H) :
    ∃ c, available w N c ∧ (∀ r, r ≤ N → v H r = w N r - c) ∧
      held v N H = 1 - 2^N*c := by
  let c := fair N * changed v N H
  have q : ∀ r, r ≤ N → v H r = w N r - c := by
    intro r p
    have t := equal_release g.1 l p
    rw [g.2 _ le_rfl r p] at t
    change v H r = w N r - fair N * changed v N H
    linarith
  refine ⟨c,⟨mul_nonneg (pos _).le (sub_nonneg.mpr (bounded g.1 l).2),?_⟩,q,?_⟩
  · intro r p
    have y := g.1.nonneg H r (p.trans l)
    rw [q r p] at y
    linarith
  · unfold c
    rw [← mul_assoc,Flow.inverse,one_mul,changed]
    ring

/-- Spend exactly c in a single additional gap. After that, no
    further changes. This witnesses the simultaneous endpoints. -/
def once (w : Rates) (N : ℕ) (c : ℝ) : Rates := fun t r =>
  if t ≤ N then w t r
  else if r ≤ N then w N r - c else if r=N+1 then c else 0

theorem once_law (h : Law w) (a : available w N c) : same w (once w N c) N := by
  refine ⟨⟨by simp [once,h.start],?_,(transport _).mpr ?_⟩,fun t p r _ => by simp [once,p]⟩
  · intro t r l
    unfold once
    split
    · exact h.nonneg t r l
    split
    · exact sub_nonneg.mpr (a.2 _ (by assumption))
    split
    · exact a.1
    exact le_rfl
  intro t r l
  rcases lt_trichotomy t N with p|p|p
  · simp only [once,ite_eq_left p.le,ite_eq_left (show t+1≤N by omega)]
    exact Flow.split h _ _ l
  · subst t
    simp [once,l]
  simp [once,show ¬t≤N by omega,show ¬t+1≤N by omega,show t ≠ N by omega]

theorem once_at (h : Law w) (a : available w N c) {H} (l : N<H) :
    held (once w N c) N H = 1 - 2^N*c := by
  obtain ⟨b,_,q,g⟩ := withdraw (once_law h a) l.le
  have z := q 0 (by omega)
  simp only [once,ite_eq_right (show ¬ H≤N by omega),ite_eq_left (Nat.zero_le N)] at z
  rwa [show b=c by linarith] at g

theorem at_any_deadline (h : Law w) (N H : ℕ) (l : N<H) (x : ℝ) :
    (∃ v, same w v N ∧ held v N H=x) ↔
    ∃ c, available w N c ∧ x=1-2^N*c := by
  constructor
  · rintro ⟨v,g,rfl⟩
    obtain ⟨c,p,_,e⟩ := withdraw g l.le
    exact ⟨c,p,e⟩
  rintro ⟨c,p,rfl⟩
  exact ⟨_,once_law h p,once_at h p l⟩

end Reserve

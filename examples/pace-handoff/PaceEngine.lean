import LeverMotion

/- No initial population is requested. The first payment can be
   any positive fraction up to one half. All such runs have the
   same last change. The initial split still prices quiet. -/
noncomputable section
namespace PaceEngine
open Pattern Flow Lever LeverUnique LeverMotion PaceTrial
variable {n t : ℕ} {w : Rates} {x : ℝ}

def stops (w : Rates) (h : ℕ) :=
  0<w h h ∧ ∀ j, h≤j → w (j+1) (j+1)=0

theorem result (a : 0<x) (b : 2*x≤1) (p : 1≤n) (u : first n t) (r : Runs n x w) :
    stops w (t+1) ∧ ∀ j, t+1≤j → w j 0=1-2*x := by
  have f := forced r (forward a b p u)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [f _ _ le_rfl,arrives]
    exact mul_pos (by positivity) (pos t)
  · intro j l
    rw [f _ _ le_rfl]
    exact late x (by omega) (by omega) (by omega)
  intro j l
  rw [f _ _ (Nat.zero_le _)]
  exact idle x l

theorem nineteen (a : 0<x) (b : 2*x≤1) :
    (∃ v, Runs 16 x v) ∧
    (∀ v, Runs 16 x v → stops v 19 ∧ ∀ j, 19≤j → v j 0=1-2*x) :=
  ⟨⟨_,forward a b (by decide) choice⟩,fun _ h => result a b (by decide) choice h⟩

theorem freedom {q : ℝ} (a : 0≤q) (b : q<1) :
    ∃ x v, 0<x ∧ 2*x≤1 ∧ Runs 16 x v ∧ stops v 19 ∧ ∀ j, 19≤j → v j 0=q := by
  let x := (1-q)/2
  have p : 0<x := by unfold x;linarith
  have u : 2*x≤1 := by unfold x;linarith
  obtain ⟨⟨v,r⟩,g⟩ := nineteen p u
  obtain ⟨s,t⟩ := g v r
  exact ⟨x,v,p,u,r,s,fun j l => by rw [t j l];unfold x;ring⟩

/-- Exact timing at an independently fixed quarter input, yet the
    quiet share is one half. -/
theorem quarter :
    ∃ v, Runs 16 (1/4) v ∧ stops v 19 ∧ ∀ j, 19≤j → v j 0=1/2 := by
  obtain ⟨⟨v,h⟩,g⟩ := nineteen (x:=1/4) (by norm_num) (by norm_num)
  exact ⟨v,h,(g v h).1,fun j l => by rw [(g v h).2 j l];norm_num⟩

theorem silent (n : ℕ) (p : 0<n) :
    Runs n 0 (Settlement.stop 0) ∧ ¬∃ j, 0<Settlement.stop 0 (j+1) (j+1) := by
  have z (j : ℕ) : Settlement.stop 0 (j+1) (j+1)=0 := by simp [Settlement.stop]
  refine ⟨⟨Settlement.legal _,z 0,?_,?_⟩,?_⟩
  · intro j u _
    rw [z,one _ u];simp [Settlement.stop]
  · intro j u
    rw [z,release,one _ (by omega)]
    simp [Settlement.stop]
  rintro ⟨j,h⟩
  rw [z] at h
  exact lt_irrefl _ h

end PaceEngine

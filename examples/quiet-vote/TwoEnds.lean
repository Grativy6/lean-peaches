import Relocate

/- At gap t+1 require evidence of two possibilities. Some weight
   has never changed and some changes now. Count indivisible equal
   units per binary pattern at that gap. No target enters. -/
noncomputable section
namespace TwoEnds
open Pattern Flow Reserve Floor Units Settlement FollowUp Finset

def present (w : Rates) (t D : ℕ) :=
  Law w ∧ counted w (t+1) D ∧ 0<w (t+1) 0 ∧ 0<w (t+1) (t+1)

def capacity (t : ℕ) := 2^t+1

variable {t D : ℕ} {w : Rates}

theorem total (h : Law w) (t : ℕ) :
    held w t (t+1) + (2:ℝ)^t * w (t+1) (t+1)=1 := by
  have e := total_one h (t+1)
  rw [mass,sum_range_succ,size,Nat.cast_pow,Nat.cast_ofNat] at e
  exact e

theorem contains (h : Law w) (t : ℕ) :
    w (t+1) 0 ≤ held w t (t+1) := by
  have l : observe w (t+1) 0 ≤ held w t (t+1) := by
    apply single_le_sum (f:=observe w (t+1)) _ (mem_range.mpr (by omega))
    intro i u
    have v := mem_range.mp u
    exact mul_nonneg (size_pos _).le (h.nonneg _ _ (by omega))
  simpa [observe,size] using l

theorem unit (p : present w t D) {i} (l : i≤t+1) (v : 0<w (t+1) i) :
    1 ≤ (D:ℝ)*w (t+1) i := by
  obtain ⟨u,e⟩ := p.2.1.2 i l
  have z : (0:ℝ)<D := by exact_mod_cast p.2.1.1
  have g : (0:ℝ)<u := e ▸ mul_pos z v
  have l : 1≤u := by exact_mod_cast g
  rw [e]
  exact_mod_cast l

theorem pay (p : present w t D) :
    1 ≤ (D:ℝ)*w (t+1) 0 ∧
    D*w (t+1) 0 ≤ D*held w t (t+1) ∧
    D*held w t (t+1) + (2:ℝ)^t ≤ D := by
  have q := unit p le_rfl p.2.2.2
  have b := mul_le_mul_of_nonneg_left q (show 0 ≤ (2:ℝ)^t by positivity)
  have v := congrArg (fun x => (D:ℝ)*x) (total p.1 t)
  refine ⟨unit p (by omega) p.2.2.1,
    mul_le_mul_of_nonneg_left (contains p.1 t) (by positivity),?_⟩
  linarith

theorem minimum (p : present w t D) : capacity t ≤ D := by
  obtain ⟨a,b,c⟩ := pay p
  have : (2:ℝ)^t+1≤D := by linarith
  unfold capacity
  exact_mod_cast this

theorem sharp (t : ℕ) : ∃ w, present w t (capacity t) := by
  let v := Single.plan t 1 0
  let x := Single.vote t 1
  have ca : capacity t=Single.population t 1 := by simp [capacity,Single.population]
  have z : 0 < (capacity t:ℝ) := by unfold capacity;positivity
  have one : (capacity t:ℝ)*x=1 := by
    unfold x Single.vote
    rw [← ca,mul_one_div_cancel z.ne']
  have value : ∀ i, (capacity t:ℝ)*v t i = 1+(if i=0 then 1 else 0) := by
    intro i
    rw [ca]
    simpa using Single.cases_at t 1 0 i (by omega) rfl
  have a : available v t x := by
    refine ⟨(Single.pos _ _).le,?_⟩
    intro i _
    apply le_of_mul_le_mul_left _ z
    rw [one,value]
    split <;> norm_num
  let w := once v t x
  have final : ∀ i, i≤t+1 → (capacity t:ℝ)*w (t+1) i =
      if i=0 ∨ i=t+1 then 1 else 0 := by
    intro i l
    unfold w once
    rw [ite_eq_right (by omega : ¬t+1≤t)]
    by_cases e : i=t+1
    · subst i
      simpa using one
    rw [ite_eq_left (by omega : i≤t),mul_sub,value,one]
    by_cases y : i=0 <;> simp [y,e]
  have live : ∀ i, i≤t+1 → i=0 ∨ i=t+1 → 0<w (t+1) i := by
    intro i l e
    have g := final i l
    rw [ite_eq_left e] at g
    exact pos_of_mul_pos_right (by linarith : 0 < (capacity t:ℝ)*w (t+1) i) z.le
  refine ⟨w,(once_law (Single.works t 0 (by decide)).1 a).1,
    ⟨by unfold capacity;positivity,?_⟩,live _ (by omega) (.inl rfl),live _ le_rfl (.inr rfl)⟩
  intro i l
  exact ⟨if i=0 ∨ i=t+1 then 1 else 0,by rw [final _ l];split <;> simp⟩

end TwoEnds

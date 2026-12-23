import OutsideLCM
namespace Window.Block
open Window.K Window.Warning

variable {t x : ℕ}

def box (t i : ℕ) := bottom t+radix t*i
def stepCount (t : ℕ) := upper t/radix t+1

/-- In the short cases only a few possible complementary divisors
    remain. The count below is a budget, not an assertion of existence. -/
theorem complementary (h : Follows t x) :
    ∃ i : Fin (stepCount t),
      0 < box t i.val ∧ box t i.val ∣ pool t ∧
      Odd ((pool t/box t i.val-1)/radix t) ∧ x=pool t/box t i.val := by
  obtain ⟨w,a,c⟩ := h.2
  obtain ⟨pos,_,up⟩ := lower_bound h
  let r := pool t/x
  have e : pool t=r+radix t*(w*r) := by
    calc
      _ = x*r := (Nat.mul_div_cancel' h.1).symm
      _ = _ := by rw [c];ring
  have f : bottom t=r%radix t :=
    Eq.trans (congrArg (fun z => z%radix t) e) (Nat.add_mul_mod_self_left _ _ _)
  have lo : r/radix t<stepCount t := Nat.lt_succ_of_le (Nat.div_le_div_right up)
  have eq : box t (r/radix t)=r := by rw [box,f,Nat.mod_add_div]
  have q : pool t=x*r := (Nat.mul_div_cancel' h.1).symm
  have recover : pool t/r=x := by
    calc
      _ = x*r/r := congrArg (fun z => z/r) q
      _ = x := Nat.mul_div_cancel _ pos
  refine ⟨⟨_,lo⟩,?_⟩
  simp only [eq,recover]
  exact ⟨pos,⟨x,by rw [mul_comm];exact q⟩,
    by rwa [c,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left w (show 0<radix t from Nat.two_pow_pos _)],True.intro⟩

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def admissible (t i : ℕ) :=
  0 < box t i ∧ box t i ∣ pool t ∧ Odd ((pool t/box t i-1)/radix t)

instance (t i : ℕ) : Decidable (admissible t i) := by unfold admissible;infer_instance

theorem gap15 : stepCount 3=11 ∧
    ∀ i : Fin (stepCount 3), admissible 3 i.val → pool 3/box 3 i.val=65 := by
  decide +kernel

theorem gap31 : stepCount 4=17 ∧
    ∀ i : Fin (stepCount 4), ¬ admissible 4 i.val := by
  decide +kernel

theorem only65 (h : Follows 3 x) : x=65 := by
  obtain ⟨i,a,b,c,e⟩ := complementary h
  exact e.trans (gap15.2 i ⟨a,b,c⟩)

theorem real65 : Follows 3 65 := by
  exact ⟨by decide +kernel,1,by decide,by decide +kernel⟩

theorem short_17 : position 3 65=1039 ∧
    (ways (position 3 65) (limit 3)).trailingZeros = 17 := by
  rw [show ways (position 3 65) (limit 3)=(along (position 3 65) (limit 3)).2 by rw [along_exact]]
  decide +kernel

theorem gone15 (h : Candidate 3 x) (odd : Odd x) : False := by
  have e := (h.follows (by decide) odd)
  have v := h.2.2
  rw [only65 e,show ways (position 3 65) (limit 3)=(along (position 3 65) (limit 3)).2 by
    rw [along_exact]] at v
  exact (by decide +kernel : ¬ 2^(2*limit 3)∣(along (position 3 65) (limit 3)).2) v

theorem gone31 (h : Follows 4 x) : False := by
  obtain ⟨i,a,b,c,_⟩ := complementary h
  exact gap31.2 i ⟨a,b,c⟩

end Window.Block

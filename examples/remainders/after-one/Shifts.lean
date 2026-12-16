import Price

/-! Translating every entry by a multiple of the old period provides the
matching lower bound, with the original record and period table fixed. -/
noncomputable section
namespace PrimeWorkshop.Common
open Finset CleanPeaches.Residue
variable {I : Type*} [DecidableEq I] (v : I → ℕ) (s : Finset I)

def slide (k : ℕ) (i : I) := v i + k

omit [DecidableEq I] in
theorem stay (k : ℕ) : period (slide v k) s = period v s := by
  apply Nat.dvd_antisymm
  · exact (divides v s _).mpr fun i hi j hj ↦
      Nat.ModEq.add_right_cancel' k (same (slide v k) s hi hj)
  · exact (divides (slide v k) s _).mpr fun i hi j hj ↦
      (same v s hi hj).add_right k

theorem translated (size : 3 ≤ s.card) (k : ℕ) :
    known v s (slide v (k*period v s)) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<s.card by omega)
  refine ⟨?_,fun j _ ↦ (stay v (s.erase j) _).symm⟩
  rw [from_member v s hi,from_member (slide v _) s hi,stay]
  exact congrArg some (Class.ext rfl (by simp [make,slide,Nat.add_mod]))

theorem distinguish (size : 3 ≤ s.card) (k l : ℕ)
    (h : outputs (slide v k) s (slide v l)) : k ≡ l [MOD joint v s] := by
  rw [joint_iff]
  intro i hi
  obtain ⟨j,hj,ne⟩ := exists_mem_ne (show 1<s.card by omega) i
  have ok := mem_erase.mpr ⟨ne,hj⟩
  have e := h i hi
  rw [from_member (slide v k) (s.erase i) ok,from_member (slide v l) (s.erase i) ok,
    stay, stay] at e
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (v j))
    (show v j + k ≡ v j + l [MOD after v s i] from congrArg Class.base (Option.some.inj e))

variable {A : Type*}

/-- Soundness for the fixed table. The alphabet is arbitrary. -/
def encodes (send : (I → ℕ) → A) :=
  ∀ a b, known v s a → known v s b → send a = send b → outputs a s b

/-- Any k distinct shifts below the joint period must get distinct labels.
With joint period zero there is no upper limit on k. -/
theorem lower [Fintype A] (size : 3 ≤ s.card) (pos : 0 < period v s)
    (send : (I → ℕ) → A) (ok : encodes v s send)
    (n : ℕ) (within : joint v s = 0 ∨ n * period v s ≤ joint v s) :
    n ≤ Fintype.card A := by
  let code : Fin n → A := fun i ↦ send (slide v (i.val*period v s))
  have inject : Function.Injective code := by
    intro i j eq
    have h := distinguish v s size _ _ (ok _ _ (translated v s size i.val)
      (translated v s size j.val) eq)
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_right pos
    rcases within with zero|bound
    · simpa only [Nat.ModEq,zero,Nat.mod_zero] using h
    · exact h.eq_of_lt_of_lt ((Nat.mul_lt_mul_of_pos_right i.isLt pos).trans_le bound)
        ((Nat.mul_lt_mul_of_pos_right j.isLt pos).trans_le bound)
  simpa using Fintype.card_le_of_injective code inject

theorem exact_lower [Fintype A] (size : 3 ≤ s.card) (hp : 0 < joint v s)
    (send : (I → ℕ) → A) (ok : encodes v s send) :
    joint v s / period v s ≤ Fintype.card A :=
  lower v s size (Nat.pos_of_dvd_of_pos (joint_dvd v s size) hp) send ok _
    (.inr (Nat.div_mul_le_self _ _))

theorem unbounded [Fintype A] (size : 3 ≤ s.card) (pos : 0 < period v s)
    (zero : joint v s = 0) (send : (I → ℕ) → A) : ¬ encodes v s send := by
  intro ok
  have := lower v s size pos send ok (Fintype.card A+1) (.inl zero)
  omega

#print axioms translated
#print axioms distinguish
#print axioms exact_lower
#print axioms unbounded
end PrimeWorkshop.Common

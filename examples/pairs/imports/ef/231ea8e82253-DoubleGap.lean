import Mathlib.Tactic

namespace LastSign.Gap
-- For integer polynomials f(2a)-f(0) is a multiple of 2a. A linear
-- polynomial can realize any pair of values with that property.
def reaches (a : ℕ) (down : Bool) (y : ℤ) :=
  ∃ u v w z : ℤ,u + 3*v = 0 ∧
    (u+2*(a:ℤ)*w) + (if down then -1 else 1)*(v+2*(a:ℤ)*z) = y

def image (a : ℕ) (down : Bool) (d : ℕ) :=
  ∀ y,reaches a down y ↔ (d:ℤ) ∣ y

theorem plus (a : ℕ) : image a false 2 := by
  intro y
  constructor
  · rintro ⟨u,v,w,z,h,rfl⟩
    refine ⟨-v+a*(w+z),?_⟩
    norm_num
    linear_combination h
  · rintro ⟨b,rfl⟩
    exact ⟨3*b,-b,0,0,by ring,by norm_num;ring⟩

theorem minus (a : ℕ) : image a true (if a%2=0 then 4 else 2) := by
  intro y
  split
  · rename_i h
    have eq : (a:ℤ) = 2 * ((a/2 : ℕ):ℤ) := by exact_mod_cast (show a=2*(a/2) by omega)
    constructor
    · rintro ⟨u,v,w,z,h,rfl⟩
      refine ⟨-v+((a/2:ℕ):ℤ)*(w-z),?_⟩
      rw [eq]
      norm_num
      linear_combination h
    · rintro ⟨b,rfl⟩
      exact ⟨3*b,-b,0,0,by ring,by norm_num;ring⟩
  · rename_i h
    have eq : (a:ℤ) = 2 * ((a/2 : ℕ):ℤ) + 1 := by exact_mod_cast (show a=2*(a/2)+1 by omega)
    constructor
    · rintro ⟨u,v,w,z,h,rfl⟩
      refine ⟨-2*v+a*(w-z),?_⟩
      norm_num
      linear_combination h
    · rintro ⟨b,rfl⟩
      let t := ((a/2:ℕ):ℤ)*b
      refine ⟨-3*t,t,b,0,by ring,?_⟩
      rw [eq]
      simp only [t,ite_true,Nat.cast_ofNat]
      ring

theorem same (a : ℕ) :
    (∀ y,reaches a false y ↔ reaches a true y) ↔ a%2=1 := by
  constructor
  · intro h
    by_contra ne
    have u := h 2
    rw [plus a 2,minus a 2,ite_eq_left (show a%2=0 by omega)] at u
    exact (by decide : ¬((2:ℤ) ∣ 2 ↔ (4:ℤ) ∣ 2)) u
  · intro h y
    rw [plus a y,minus a y,ite_eq_right (show a%2≠0 by omega)]

end LastSign.Gap

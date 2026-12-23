import LabelCost
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Finset

variable {N d B q a x l r m : ℕ}

theorem exact_cost (valid : Ends B N d q a l r) :
    (OnPlans (Fits B N d q a) q m ↔ slots l r q≤m) ∧
    (Names (Fits B N d q a) m ↔ r-l+1≤m) :=
  ⟨plan_price valid.2.1 valid.2.2.2.1.1.positive (starts valid),
    all_price valid.2.1 (starts valid)⟩

def accepts (x : ℕ) := Fits 42 2972620476 1 17 7 x

theorem edges : Ends 42 2972620476 1 17 7 84822 85110 := by
  refine ⟨by decide,by decide,by decide,⟨?_,by decide⟩,⟨?_,by decide⟩,?_,?_⟩
  · constructor <;> decide
  · constructor <;> decide
  · intro e
    have bad := e.1.below
    exact (by decide : ¬42*(17*2972620476) ≤ 42*(7*(1*(84822-1)^2)) + 1*(84822-1)^2) bad
  intro e
  exact (by decide : ¬42*(7*(1*(85110+1)^2)) ≤ 42*(17*2972620476)+1*(85110+1)^2)
    e.1.above

theorem where_start (x : ℕ) : accepts x ↔ 84822≤x ∧ x≤85110 := starts edges x

theorem all_are_blocks (ok : accepts x) :
    |∑ t∈range 17,bias 2972620476 1 (x+t)| ≤ 9 := by
  have base := ((where_start _).mp ok).1
  exact chunk ok.1 ok.2 (by decide) (by omega)
    (le_trans (by decide : 42^3*2972620476≤1*84822^3)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)))

def phase (i j : Fin 17) := 84822+i.val+17*j.val

theorem complete (x : ℕ) : accepts x ↔ ∃ i j, phase i j=x := by
  rw [where_start]
  constructor
  · intro h
    exact ⟨⟨(x-84822)%17,by omega⟩,⟨(x-84822)/17,by omega⟩,by unfold phase;dsimp;omega⟩
  rintro ⟨i,j,rfl⟩
  unfold phase;omega

theorem unique (i j a b : Fin 17) : phase i j=phase a b ↔ i=a ∧ j=b := by
  unfold phase
  simp only [Fin.ext_iff]
  omega

theorem allowed (i : Fin 17) : Known 17 accepts (fun x => ∃ j,phase i j=x) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨j,rfl⟩;exact (complete _).mpr ⟨i,j,rfl⟩
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ lt
  unfold phase at *
  omega

theorem stated (i : Fin 17) :
    Valid 2972620476 1 42 84822 85127
      (univ.image (fun j : Fin 17 => Step.mk (phase i j) 17 7)) := by
  constructor
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have a := (complete _).mpr ⟨i,j,rfl⟩
    have b := (where_start _).mp a
    exact ⟨b.1,by dsimp;omega,a⟩
  intro x hx y hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  exact (allowed i).2 _ _ ⟨j,rfl⟩ ⟨k,rfl⟩

theorem seventeen_or_289 (m : ℕ) :
    (OnPlans accepts 17 m ↔ 17≤m) ∧ (Names accepts m ↔ 289≤m) := exact_cost edges

theorem bits (b : ℕ) :
    (OnPlans accepts 17 (2^b) ↔ 5≤b) ∧ (Names accepts (2^b) ↔ 9≤b) := by
  rw [(seventeen_or_289 _).1,(seventeen_or_289 _).2]
  constructor
  · constructor
    · intro h;by_contra! low
      have := Nat.pow_le_pow_right (by decide : 0<2) (show b≤4 by omega)
      omega
    exact fun ge => le_trans (by decide : 17≤2^5) (Nat.pow_le_pow_right (by decide) ge)
  constructor
  · intro h;by_contra! low
    have := Nat.pow_le_pow_right (by decide : 0<2) (show b≤8 by omega)
    omega
  exact fun ge => le_trans (by decide : 289≤2^9) (Nat.pow_le_pow_right (by decide) ge)

end Window.BlockPrice

import FirstDigit19
namespace Window.Nineteen
open Window.PrimeBand Window.Growing Window.K

def reaches (d : ℕ) (w : ℤ) :=
  ∃ y : ℤ, curve.base d+13*y^2 ≡ w [ZMOD (19:ℤ)^d]

def view (b : ℕ) : ℤ := (left b-scale*32)/361

variable {b d : ℕ} {v w : ℤ}

theorem origin : left 5=scale*32 := by decide +kernel

theorem coarse (b : ℕ) : left b ≡ scale*32 [ZMOD 361] ↔ b%342=5 := by
  have h : 2^b ≡ 2^(b%342) [MOD 361] :=
    same_cycle (by decide +kernel) (Nat.mod_modEq b _).symm
  have i := Int.natCast_modEq_iff.mpr h
  push_cast at i
  have c : left b ≡ left (b%342) [ZMOD 361] := i.mul_left _
  constructor
  · intro m
    have check : ∀ j : Fin 342, left j.val ≡ scale*32 [ZMOD 361] → j.val=5 := by
      decide +kernel
    exact check ⟨_,Nat.mod_lt b (by decide)⟩ (c.symm.trans m)
  · intro m
    rwa [m,origin] at c

theorem unpack (h : b%342=5) : left b = scale*32+361*view b := by
  have a := Int.modEq_iff_dvd.mp ((coarse _).mpr h).symm
  rw [view,Int.mul_ediv_cancel' a,add_sub_cancel]

theorem unscale (d : ℕ) (v w : ℤ) :
    scale*32+361*v ≡ scale*32+361*w [ZMOD (19:ℤ)^(d+2)] ↔
    v ≡ w [ZMOD (19:ℤ)^d] := by
  rw [pow_add,mul_comm ((19:ℤ)^d),show (19:ℤ)^2=361 by norm_num]
  exact ⟨fun e => Int.ModEq.mul_left_cancel' (by decide)
    (Int.ModEq.add_left_cancel' _ e),fun e => e.mul_left'.add_left _⟩

theorem read_in (d : ℕ) (x : ℤ) :
    ∃ i : ℕ, curve.read i ≡ curve.read x [ZMOD (19:ℤ)^d] := by
  have le := Int.emod_nonneg x (by positivity : (19:ℤ)^d≠0)
  refine ⟨(x%((19:ℤ)^d)).toNat,curve.stable ?_⟩
  rw [Int.toNat_of_nonneg le]
  exact Int.emod_emod _ _

theorem image (d : ℕ) (w : ℤ) :
    (∃ i : ℕ, curve.read i ≡ w [ZMOD (19:ℤ)^d]) ↔ reaches d w := by
  unfold reaches
  change _ ↔ ∃ y, curve.base d+curve.g*y^2 ≡ w [ZMOD curve.p^d]
  rw [←curve.image]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i,e⟩
  · rintro ⟨x,e⟩
    obtain ⟨i,h⟩ := read_in d x
    exact ⟨i,h.trans e⟩

theorem narrowed (special : b%18=5) (h : Attainable 16 (19^(d+2)) b) : b%342=5 := by
  obtain ⟨n,e⟩ := represent.mp h
  have loc := address (by omega) special e
  have form : 5+19*(n/19)=n := by rw [←loc,Nat.mod_add_div]
  have low := e.of_dvd (pow_dvd_pow (19:ℤ) (by omega : 2≤d+2))
  rw [←form,at_five,show (19:ℤ)^2=361 by decide] at low
  apply (coarse _).mp
  apply low.symm.trans
  rw [Int.modEq_iff_dvd]
  simp

theorem special_iff (special : b%18=5) (d : ℕ) :
    Attainable 16 (19^(d+2)) b ↔ b%342=5 ∧ reaches d (view b) := by
  constructor
  · intro h
    have u := narrowed special h
    obtain ⟨n,e⟩ := represent.mp h
    have loc := address (by omega) special e
    have form : 5+19*(n/19)=n := by rw [←loc,Nat.mod_add_div]
    rw [←form,at_five,unpack u,unscale] at e
    exact ⟨u,(image _ _).mp ⟨_,e⟩⟩
  · rintro ⟨u,h⟩
    obtain ⟨i,v⟩ := (image _ _).mpr h
    exact represent.mpr ⟨5+19*i,by rw [at_five,unpack u,unscale];exact v⟩

theorem exact_screen (b d : ℕ) :
    Attainable 16 (19^(d+2)) b ↔
      b%18≠17 ∧ (b%18=5 → b%342=5 ∧ reaches d (view b)) := by
  refine ⟨fun h => ⟨always_missing (by omega) h,fun e => (special_iff e _).mp h⟩,?_⟩
  rintro ⟨a,c⟩
  by_cases e : b%18=5
  · exact (special_iff e d).mpr (c e)
  exact ordinary a e _

theorem second (b : ℕ) :
    Attainable 16 361 b ↔ b%18≠17 ∧ (b%18=5 → b%342=5) := by
  have z : reaches 0 (view b) := ⟨0,by simp [Int.ModEq]⟩
  simpa only [and_iff_left z,show (19:ℕ)^(0+2)=361 by decide] using exact_screen b 0

end Window.Nineteen

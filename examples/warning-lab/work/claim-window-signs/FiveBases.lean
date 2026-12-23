import ShortTable
import Mathlib.NumberTheory.LucasLehmer
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem fixed17 : Nat.Prime (2^17-1) := by
  exact lucas_lehmer_sufficiency 17 (by decide) (by norm_num)

theorem fixed19 : Nat.Prime (2^19-1) := by
  exact lucas_lehmer_sufficiency 19 (by decide) (by norm_num)

theorem fixed31 : Nat.Prime (2^31-1) := by
  exact lucas_lehmer_sufficiency 31 (by decide) (by norm_num)

theorem fixed127 : Nat.Prime (2^127-1) := by
  exact lucas_lehmer_sufficiency 127 (by decide) (by norm_num)

theorem three_terms (dv : t ∣ 2^43-1) :
    ∃ x∈([1,431] : List ℕ), ∃ y∈([1,9719] : List ℕ),
      ∃ z∈([1,2099863] : List ℕ), x*y*z=t := by
  rw [show (2:ℕ)^43-1=431*9719*2099863 by decide] at dv
  obtain ⟨v,z,hv,hz,rfl⟩ := Nat.dvd_mul.mp dv
  obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hv
  exact ⟨x,by simpa using (Nat.dvd_prime (by norm_num : Nat.Prime 431)).mp hx,
    y,by simpa using (Nat.dvd_prime (by norm_num : Nat.Prime 9719)).mp hy,
    z,by simpa using (Nat.dvd_prime (by norm_num : Nat.Prime 2099863)).mp hz,rfl⟩

theorem both43 (h : c=1 ∨ c=15) : ¬Survives 43 c := by
  have check : ∀ u∈([1,15] : List ℕ), ∀ x∈([1,431] : List ℕ),
      ∀ y∈([1,9719] : List ℕ), ∀ z∈([1,2099863] : List ℕ),
      ¬target 43 u (x*y*z) := by unfold target;decide +kernel
  rintro ⟨t,dv,f⟩
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := three_terms dv
  exact check c (by simpa using h) x hx y hy z hz f

theorem no_17_1 : ¬Survives 17 1 := by
  apply simple fixed17 <;> unfold target <;> decide +kernel

theorem no_17_9 : ¬Survives 17 9 := by
  apply simple fixed17 <;> unfold target <;> decide +kernel

theorem no_19_1 : ¬Survives 19 1 := by
  apply simple fixed19 <;> unfold target <;> decide +kernel

theorem no_19_77 : ¬Survives 19 77 := by
  apply simple fixed19 <;> unfold target <;> decide +kernel

theorem no_31_1 : ¬Survives 31 1 := by
  apply simple fixed31 <;> unfold target <;> decide +kernel

theorem no_31_6 : ¬Survives 31 6 := by
  apply simple fixed31 <;> unfold target <;> decide +kernel

theorem no_31_11 : ¬Survives 31 11 := by
  apply simple fixed31 <;> unfold target <;> decide +kernel

theorem no_127_1 : ¬Survives 127 1 := by
  apply simple fixed127 <;> unfold target <;> decide +kernel

theorem no_127_15 : ¬Survives 127 15 := by
  apply simple fixed127 <;> unfold target <;> decide +kernel

end Window.Signs

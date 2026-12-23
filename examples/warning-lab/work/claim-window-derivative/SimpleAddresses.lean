import LiftPrice
noncomputable section
namespace Window.Derivative
open Window.K Window.Roots Window.Settling Window.Missing Window.Samples Window.Warning Window.Warning.Lift

variable {k p : ℕ} {z : D}

def responds (k p i : ℕ) := response (2^p) i k%2=1

theorem cheapest (hi : k<2*2^p) (hk : 0<k) (root : z∈places k)
    (ask : responds k p (addr p z)) :
    height k z+p=fee k := by
  have t := price hi hk (s:=0) root (responsive _ p 0 _ hi ask)
  exact t

theorem higher_price (hi : k<2*2^p) (hk : 0<k) (root : z∈places k)
    (quiet : ¬responds k p (addr p z)) : fee k<height k z+p := by
  let q := orderCap k
  let d := q+(q+1)
  let a := p+fee k+(d+1)
  let n := addr a z
  have cert := default_safe hk
  have deep : Deep k q (d+1) := by unfold Deep d;omega
  have large : radiusBits k (d+1) z≤a := by unfold radiusBits a;omega
  have ok := prefix_passes cert deep root large
  have r : n%2^p=addr p z := prefix_low z (by unfold a;omega)
  have unchanged := response_fixed p k (addr p z) (n/2^p) hi
  rw [←r,Nat.mod_add_div,r] at unchanged
  have even : response (2^p) n k%2=0 := by
    unfold responds at quiet
    omega
  have h : 2^(d+1) ∣ ways (n+2^(p+d)) k := by
    rw [Nat.dvd_iff_mod_eq_zero,pulse n k p d hi,←Nat.mod_add_mod,
      Nat.mod_eq_zero_of_dvd ok,zero_add,pow_succ,Nat.mul_mod_mul_left,even,mul_zero]
  have u := (shifted cert deep root ((room cert deep root).trans large)
    (p+d) (by unfold d;omega) large).mp h
  unfold radiusBits at u
  omega

theorem minimum_test (hi : k<2*2^p) (hk : 0<k) (root : z∈places k) :
    fee k≤height k z+p ∧
    (height k z+p=fee k ↔ responds k p (addr p z)) := by
  by_cases h : responds k p (addr p z)
  · have e := cheapest hi hk root h
    exact ⟨e.ge,iff_of_true e h⟩
  · have e := higher_price hi hk root h
    exact ⟨e.le,iff_of_false e.ne' h⟩

-- All responsive input addresses are occupied at every depth.
theorem response_survives {r d : ℕ} (hi : k<2*2^p) (ask : responds k p r) :
    r%2^p ∈ support k p d 0 := by
  let t := inverse p k r 0 d
  refine support_iff.mpr ⟨r+2^p*t,Nat.zero_le _,?_,Nat.add_mul_mod_self_left _ _ _⟩
  apply Nat.dvd_of_mod_eq_zero
  exact (reaches p k r d _ hi ask).trans (Nat.zero_mod _)

theorem response_root {r : ℕ} (hk : 0<k) (hi : k<2*2^p) (ask : responds k p r) :
    ∃ z∈places k, addr p z=r%2^p := by
  have h := response_survives (d:=Window.Missing.cost k p) hi ask
  rw [stabilize hk le_rfl] at h
  exact Finset.mem_image.mp h

theorem minimum_exists (hk : 0<k) :
    ∃ z∈places k, height k z+k.log2=fee k := by
  obtain ⟨r,h,v⟩ := response_root hk (cap k) (first_branch hk)
  refine ⟨r,h,cheapest (cap k) hk h ?_⟩
  rw [v,Nat.zero_mod]
  exact first_branch hk

end Window.Derivative

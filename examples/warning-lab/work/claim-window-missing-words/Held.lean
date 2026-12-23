import PlateauCount
namespace Window.Missing
open Finset Window.K Window.Samples Window.Warning

variable {k p s d L r v N M n y : ℕ} {xs : List Seed}

theorem at_base (p s n : ℕ) :
    n%stride p s + stride p s * (n/stride p s) = n := Nat.mod_add_div _ _

theorem stay_close (hi : k<2*2^p) (st : Stable k p s (n%stride p s) v)
    (depth : v≤M) (paid : M≤d)
    (left : 2^d ∣ ways n k) (right : 2^d ∣ ways y k)
    (low : n%stride p s=y%stride p s) :
    n%2^(p+s+(d-M))=y%2^(p+s+(d-M)) := by
  let b := d-M
  have e : v+b≤d := by unfold b;omega
  have an := Nat.modEq_zero_iff_dvd.mpr (lowers _ e left)
  have ay := Nat.modEq_zero_iff_dvd.mpr (lowers _ e right)
  have c : reading k p s (n%stride p s) (n/stride p s) ≡
      reading k p s (n%stride p s) (y/stride p s) [MOD 2^(v+b)] := by
    rw [reading,reading,at_base,low,at_base]
    exact an.trans ay.symm
  have z := (st.precision hi _ _ _).mp c
  exact (Window.Address.divide_iff n y).mpr ⟨low,z⟩

-- Once the actual survivors are on the verified list there is no
-- extra split for d-M additional places, even at the largest slope cost.
theorem hold (hi : k<2*2^p) (checked : xs.all (valid k p s)=true)
    (upper : xs.all (fun z => decide (z.2≤M))=true) (paid : M≤d)
    (base : support k (p+s) d N=proj xs (p+s)) :
    (support k (p+s+(d-M)) d N).card=(proj xs (p+s)).card := by
  let B := p+s+(d-M)
  have le : p+s≤B := Nat.le_add_right _ _
  rw [←base,projection le]
  symm
  apply Finset.card_image_iff.mpr
  intro a ha b hb eq
  obtain ⟨x,xl,xh,rfl⟩ := support_iff.mp ha
  obtain ⟨y,yl,yh,rfl⟩ := support_iff.mp hb
  dsimp only at eq
  have lo := Nat.pow_dvd_pow 2 le
  rw [Nat.mod_mod_of_dvd _ lo,Nat.mod_mod_of_dvd _ lo] at eq
  have v : x%2^(p+s)∈proj xs (p+s) := base ▸ support_iff.mpr ⟨x,xl,xh,rfl⟩
  obtain ⟨⟨r,j⟩,mem,reg⟩ := List.mem_map.mp (List.mem_toFinset.mp v)
  obtain ⟨small,good,_⟩ := valid_iff.mp (List.all_eq_true.mp checked _ mem)
  change r%stride p s=x%stride p s at reg
  rw [Nat.mod_eq_of_lt small] at reg
  have depth : j≤M := of_decide_eq_true (List.all_eq_true.mp upper _ mem)
  rw [reg] at good
  exact stay_close hi good depth paid xh yh eq

theorem at_maximum14 (lo : 12≤d) (N : ℕ) :
    (support 14 (d-1) d N).card=12 := by
  have h := hold (by decide) verified14 upper14 (by omega) (at14_long lo N)
  rwa [count14.2.2.1,show 3+5+(d-9)=d-1 by omega] at h

theorem at_maximum46 (lo : 16≤d) (N : ℕ) :
    (support 46 (d-3) d N).card=44 := by
  have h := hold (by decide) verified46 upper46 lo (width13 lo N)
  rwa [count46.2.2.1,show 5+8+(d-16)=d-3 by omega] at h

end Window.Missing

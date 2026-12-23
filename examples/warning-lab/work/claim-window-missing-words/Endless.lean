import Catch
namespace Window.Missing
open Finset Window.K Window.Warning Window.Samples

-- A base row and the binary order of its first difference.
abbrev Seed := ℕ × ℕ

def valid (k p s : ℕ) (z : Seed) :=
  let x := (along z.1 k).2
  let y := (along (z.1+stride p s) k).2
  decide (z.1<stride p s ∧ z.2≤2*s ∧ 2^z.2 ∣ x ∧
    (y-x)%2^(z.2+1)=2^z.2)

def proj (xs : List Seed) (L : ℕ) := (xs.map (fun z => z.1%2^L)).toFinset

variable {k p s r v d N L : ℕ} {xs : List Seed}

theorem valid_iff :
    valid k p s (r,v)=true ↔ r<stride p s ∧ Stable k p s r v ∧ 2^v ∣ ways r k := by
  have h := Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self v)
  simp only [valid,along_exact,decide_eq_true_eq,Stable,Window.Samples.slope,Nat.ModEq]
  rw [Nat.mod_eq_of_lt h]
  tauto

theorem sits (hi : k<2*2^p) (st : Stable k p s r v)
    (good : 2^v ∣ ways r k) (d N : ℕ) (low : L≤p+s) :
    r%2^L ∈ support k L d N := by
  let a := reverseDigits k p s r v 0 d
  have high : 2^(v+d) ∣ ways (r+stride p s*a) k :=
    Nat.modEq_zero_iff_dvd.mp (st.reach hi 0 d (Nat.modEq_zero_iff_dvd.mpr good))
  have late := arbitrarily_late hi (dvd_trans
    (Nat.pow_dvd_pow _ (by omega : d≤v+d)) high) L N
  unfold stride at late
  rwa [low_places low (Nat.add_mul_mod_self_left r (2^(p+s)) a)] at late

theorem entire (hi : k<2*2^p) (check : xs.all (valid k p s)=true)
    (d N : ℕ) (low : L≤p+s) : proj xs L ⊆ support k L d N := by
  intro i mem
  obtain ⟨⟨a,v⟩,it,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  obtain ⟨_,h,g⟩ := valid_iff.mp (List.all_eq_true.mp check _ it)
  exact sits hi h g d N low

theorem combine {upper : List ℕ} {b c : ℕ}
    (hi : k<2*2^p) (check : xs.all (valid k p s)=true)
    (filter : ∀ n, 2^c ∣ ways n k → n%2^b ∈ upper)
    (projection : ((upper).map (fun i => i%2^L)).toFinset=proj xs L)
    (lo : L≤b) (low : L≤p+s) (paid : c≤d) (N : ℕ) :
    support k L d N = proj xs L := by
  apply Finset.Subset.antisymm _ (entire hi check d N low)
  rw [←projection]
  exact inside filter lo paid N

-- A certified list is a permanent lower bound even for much wider tests.
theorem forever (hi : k<2*2^p) (check : xs.all (valid k p s)=true)
    {b : ℕ} (lo : b≤p+s) (big : b≤L) (d N : ℕ) :
    (proj xs b).card≤(support k L d N).card := by
  have le := Finset.card_le_card (entire hi check d N lo)
  rw [Window.Missing.projection big] at le
  exact le.trans Finset.card_image_le

end Window.Missing

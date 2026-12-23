import NeverEmpty
noncomputable section
namespace Window.Derivative
open Window.K Window.Roots Window.Settling Window.Missing
variable {k d n q L a b : ℕ} {z : D}

def addr (L : ℕ) (z : D) := (view L z).val

theorem prefix_low (z : D) (lo : a≤b) :
    addr b z % 2^a = addr a z :=
  (at_address z _ _).mp (coarsen lo (residue z b))

theorem prefix_bound (z : D) (a : ℕ) : addr a z < 2^a := ZMod.val_lt _

theorem earlier_prefix {x y : D} (small : a≤b)
    (e : addr b x=addr b y) : addr a x=addr a y := by
  rw [←prefix_low x small,e,prefix_low y small]

theorem addr_matches (z : D) (low : a≤b) :
    view a (addr b z:D)=view a z := coarsen low (residue _ _)

theorem add_at (z : D) (lo : a≤b) (j : ℕ) :
    view a ((↑(addr b z+2^j : ℕ)):D)=view a z ↔ a≤j := by
  rw [←addr_matches z lo, map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [sub_add_eq_sub_sub,sub_self,zero_sub,dvd_neg]
  exact_mod_cast Nat.pow_dvd_pow_iff_le_right (by decide : 1<2) (l:=j) (k:=a)

theorem shifted (cert : Safe k q) (deep : Deep k q d) (h : z∈places k)
    (low : q+1≤a) (j : ℕ) (jok : q+1≤j) (adequate : radiusBits k d z≤a) :
    2^d ∣ ways (addr a z+2^j) k ↔ radiusBits k d z≤j :=
  (pass_at cert deep h ((add_at z low j).mpr jok)).trans (add_at z adequate j)

theorem prefix_passes (cert : Safe k q) (deep : Deep k q d)
    (h : z∈places k) (hi : radiusBits k d z≤a) : 2^d∣ways (addr a z) k := by
  have e := addr_matches z hi
  exact (pass_at cert deep h (coarsen (room cert deep h) e)).mpr e

-- Change the first place immediately outside the guaranteed radius.
theorem first_split (cert : Safe k q) (deep : Deep k q d)
    (h : z∈places k) (hi : radiusBits k d z≤a) :
    2^d ∣ ways (addr a z+2^radiusBits k d z) k :=
  (shifted cert deep h ((room cert deep h).trans hi) _ (room cert deep h) hi).mpr le_rfl

end Window.Derivative

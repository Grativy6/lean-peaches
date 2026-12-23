import SimpleAddresses
import ZeroPlaces
noncomputable section
namespace Window.Derivative
open scoped Classical
open Finset Window.K Window.Roots Window.Settling Window.Missing Window.Warning Window.Warning.Lift
variable {k p : ℕ} {z x : D}

-- A stable branch of ordinary input rows gives a unique root above
-- its low address. No binary root can share a responsive address.
theorem one_per (hk : 0<k) (hi : k<2*2^p) (rz : z∈places k) (rx : x∈places k)
    (eq : addr p z=addr p x) (ask : responds k p (addr p z)) : z=x := by
  let q := orderCap k
  let d := q+(q+1)
  let a := addr (p+d) z
  let b := addr (p+d) x
  have cert := default_safe hk
  have deep : Deep k q d := Nat.le_add_left _ _
  have ok {w : D} (r : w∈places k) (h : responds k p (addr p w)) :
      2^d ∣ ways (addr (p+d) w) k := by
    have c := cheapest hi hk r h
    exact prefix_passes cert deep r (by unfold radiusBits;omega)
  have g : 2^d ∣ ways a k := ok rz ask
  have h : 2^d ∣ ways b k := ok rx (eq ▸ ask)
  have ar : a%2^p=addr p z := prefix_low _ (Nat.le_add_right _ d)
  have br : b%2^p=addr p z := (prefix_low x (Nat.le_add_right p d)).trans eq.symm
  have reading : column p k (addr p z) (a/2^p)%2^d=column p k (addr p z) (b/2^p)%2^d := by
    have u : addr p z+2^p*(a/2^p)=a := by rw [←ar,Nat.mod_add_div]
    have v : addr p z+2^p*(b/2^p)=b := by rw [←br,Nat.mod_add_div]
    rw [column,column,u,v,Nat.mod_eq_zero_of_dvd g,Nat.mod_eq_zero_of_dvd h]
  have u := reflects _ _ _ _ hi ask _ _ reading
  have v := (Window.Address.divide_iff (a:=p) (L:=d) a b).mpr ⟨ar.trans br.symm,u⟩
  rw [Nat.mod_eq_of_lt (prefix_bound z _),Nat.mod_eq_of_lt (prefix_bound x _)] at v
  have smaller := earlier_prefix (by unfold d q;omega : orderCap k+1≤p+d) v
  exact distinct cert rz rx (ZMod.val_injective _ smaller)

def floorSet (k : ℕ) := (places k).filter (fun z => height k z+k.log2=fee k)

theorem cheapest_card (hk : 0<k) :
    (floorSet k).card=2^Cover.zeros (k.log2+1) k := by
  rw [←Cover.live_card k hk]
  apply card_bij (fun z _ => addr k.log2 z)
  · intro z hz
    obtain ⟨h,e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_range.mpr (prefix_bound _ _), (minimum_test (cap k) hk h).2.mp e⟩
  · intro z hz x hx e
    obtain ⟨h,w⟩ := mem_filter.mp hz
    exact one_per hk (cap k) h (mem_filter.mp hx).1 e ((minimum_test (cap k) hk h).2.mp w)
  · intro i hi
    obtain ⟨l,a⟩ := mem_filter.mp hi
    obtain ⟨z,root,low⟩ := response_root hk (cap k) a
    rw [Nat.mod_eq_of_lt (mem_range.mp l)] at low
    exact ⟨z,mem_filter.mpr ⟨root,cheapest (cap k) hk root (by rwa [low])⟩,low⟩

theorem floor_bound (hk : 0<k) :
    2^Cover.zeros (k.log2+1) k ≤ (places k).card := by
  rw [←cheapest_card hk]
  exact card_le_card (filter_subset _ _)

end Window.Derivative

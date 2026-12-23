import RowClass
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {k n b y x a d h i : ℕ}

def slice (k b y a d : ℕ) :=
  (states k b y).filter (fun n => n≡a [MOD 2^d])

def space (m d a : ℕ) :=
  if d≤m then 2^(m-d) else if a%2^d<2^m then 1 else 0

theorem capacity (m d a : ℕ) : (cylinder m d a).card=space m d a := by
  rw [space]
  split
  · next ok => exact cylinder_size _ ok
  next small =>
    have lt : (2:ℕ)^m<2^d := Nat.pow_lt_pow_right (by decide) (by omega)
    have one (n : ℕ) : n∈cylinder m d a ↔ n<2^m ∧ n=a%2^d := by
      rw [in_cell,Nat.ModEq]
      exact and_congr_right fun h => by rw [Nat.mod_eq_of_lt (h.trans lt)]
    split
    · next fits =>
      have e : cylinder m d a={a%2^d} := by
        ext n;rw [one,mem_singleton];omega
      rw [e,card_singleton]
    · next no =>
      have e : cylinder m d a=∅ := by
        ext n;rw [one];simp;omega
      rw [e,card_empty]

theorem mem_slice : n∈slice k b y a d ↔
    n<2^(k.log2+b) ∧ n≡a [MOD 2^d] ∧ ways n k≡y [MOD 2^b] := by
  rw [slice,mem_filter,states,mem_filter,mem_range]
  tauto

theorem whole (ok : ∀ n, n≡a [MOD 2^d] → 2^b∣ways n k)
    (low : 2^b∣y) :
    (slice k b y a d).card=space (k.log2+b) d a := by
  rw [←capacity]
  congr 1
  ext n
  rw [in_cell,mem_slice]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,
    (Nat.modEq_zero_iff_dvd.mpr (ok _ h.2)).trans (Nat.modEq_zero_iff_dvd.mpr low).symm⟩⟩

theorem Live.mass (L : Live k i d h) (same : i≡a [MOD 2^d])
    (low : 2^h∣y) (b : ℕ) :
    (slice k b y a d).card =
      if h≤b then 2^(k.log2+h-d) else space (k.log2+b) d a := by
  rw [show slice k b y a d=slice k b y i d by
    ext n;rw [mem_slice,mem_slice]
    exact and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun x => x.trans same.symm,fun x => x.trans same⟩]
  split
  · next le =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    have e : slice k (h+j) y i d = cylinder (k.log2+(h+j)) (d+j) (follow k i d h y j) := by
      ext n
      rw [in_cell,mem_slice,L.unique low]
    have := L.room
    rw [e,cylinder_size _ (by omega),show k.log2+(h+j)-(d+j)=k.log2+h-d by omega]
  · next gt =>
    have dv := Nat.pow_dvd_pow 2 (by omega : b≤h)
    rw [whole (fun _ hx => dvd_trans dv (L.neighbors hx)) (dvd_trans dv low)]
    simp only [space,show i%2^d=a%2^d from same]

def Fixed (k a d h : ℕ) := ∀ ⦃n⦄, n≡a [MOD 2^d] → HasDepth (ways n k) h

theorem Fixed.mass (dead : Fixed k a d h) (low : 2^(h+1)∣y) (b : ℕ) :
    (slice k b y a d).card =
      if b≤h then space (k.log2+b) d a else 0 := by
  split
  · next le =>
    exact whole (fun _ hx => dvd_trans (Nat.pow_dvd_pow _ le) (dead hx).1)
      (dvd_trans (Nat.pow_dvd_pow _ (by omega)) low)
  · next gt =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro n hit
    obtain ⟨_,hx,f⟩ := mem_slice.mp hit
    have m := f.of_dvd (Nat.pow_dvd_pow _ (by omega : h+1≤b))
    exact (dead hx).2 (Nat.modEq_zero_iff_dvd.mp (m.trans (Nat.modEq_zero_iff_dvd.mpr low)))

end Window.Spill

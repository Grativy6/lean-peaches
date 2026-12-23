import LocalSlope
noncomputable section
namespace Window.Derivative
open Window.Settling Finset

-- Keep e old places, then let the remaining digits range freely.
def copies (z : D) (L e : ℕ) : Finset ℕ :=
  let t := min L e
  (range (2^(L-e))).image fun i => (view t z).val+2^t*i

theorem number (z : D) (L e : ℕ) : (copies z L e).card=2^(L-e) := by
  have inj : Function.Injective (fun i : ℕ => (view (min L e) z).val+2^(min L e)*i) :=
    fun _ _ h => Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.add_left_cancel h)
  rw [copies]
  dsimp only
  rw [card_image_of_injective _ inj,card_range]

theorem at_address (z : D) (i L : ℕ) :
    view L (i:D)=view L z ↔ i%2^L=(view L z).val := by
  rw [map_natCast]
  constructor
  · intro h
    rw [←h,ZMod.val_natCast]
  · intro h
    apply ZMod.val_injective
    rwa [ZMod.val_natCast]

theorem residue (z : D) (L : ℕ) :
    view L ((view L z).val:D) = view L z := by
  rw [map_natCast]
  exact ZMod.natCast_zmod_val (view L z)

theorem membership {z : D} {b L e : ℕ} :
    b ∈ copies z L e ↔ b<2^L ∧ view (min L e) (b:D)=view (min L e) z := by
  let t := min L e
  have base : (view t z).val<2^t := ZMod.val_lt _
  have align : 2^L=2^t*2^(L-e) := by
    rw [←pow_add,show t+(L-e)=L by unfold t;omega]
  rw [at_address]
  change b ∈ (range (2^(L-e))).image (fun i => (view t z).val+2^t*i) ↔
    b<2^L ∧ b%2^t=(view t z).val
  constructor
  · intro mem
    obtain ⟨i,low,rfl⟩ := mem_image.mp mem
    have high := Nat.mul_le_mul_left (2^t) (mem_range.mp low)
    rw [Nat.mul_succ] at high
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt base]
    exact ⟨by omega,rfl⟩
  · rintro ⟨l,bits⟩
    refine mem_image.mpr ⟨b/2^t,mem_range.mpr ?_,?_⟩
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t),Nat.mul_comm]
      exact l.trans_eq align
    · rw [←bits,Nat.mod_add_div]

theorem address_of {z : D} {e n : ℕ} (same : view e (n:D)=view e z) (L : ℕ) :
    n%2^L ∈ copies z L e := by
  refine membership.mpr ⟨Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩
  rw [at_address,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (min_le_left L e))]
  exact (at_address z _ _).mp (coarsen (min_le_right _ _) same)

theorem continue_at {z : D} {b L e : ℕ} (h : b∈copies z L e) :
    ∃ n : ℕ, n%2^L=b ∧ view e (n:D)=view e z := by
  obtain ⟨low,c⟩ := membership.mp h
  rcases le_total e L with le|le
  · rw [min_eq_right le] at c
    exact ⟨b,Nat.mod_eq_of_lt low,c⟩
  · rw [min_eq_left le] at c
    refine ⟨_,?_,residue z e⟩
    have v := (at_address z _ _).mp (coarsen le (residue z e))
    rw [v,←c,map_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt low]

end Window.Derivative

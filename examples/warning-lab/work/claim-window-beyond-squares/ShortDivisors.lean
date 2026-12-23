import Packing
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

open scoped Classical
variable {M k A H J L a d m j : ℕ}

def lower (m H : ℕ) := (Icc 1 H).filter (fun x => x∣m ∧ x≤m/x)

theorem lower_half (small : m≤H*H) : m.divisors.card≤2*(lower m H).card := by
  let s := lower m H
  have inside (d) (p : 0<d) (dv : d∣m) (lo : d≤m/d) : d∈s := by
    have sq : d*d ≤ H*H := ((Nat.mul_le_mul_right _ lo).trans_eq
      (Nat.div_mul_cancel dv)).trans small
    have cap : d≤H := by
      by_contra! gt;exact (Nat.mul_lt_mul_of_lt_of_lt gt gt).not_ge sq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p,cap⟩,dv,lo⟩
  have inc : m.divisors ⊆ s ∪ s.image (fun d => m/d) := by
    intro d hd
    have p := Nat.pos_of_mem_divisors hd
    obtain ⟨dv,nz⟩ := Nat.mem_divisors.mp hd
    rcases le_total d (m/d) with le|ge
    · exact mem_union_left _ (inside _ p dv le)
    have eq := Nat.div_div_self dv nz
    refine mem_union_right _ (mem_image.mpr ⟨m/d,?_,eq⟩)
    exact inside _ (Nat.div_pos (Nat.le_of_dvd (by omega) dv) p)
      (Nat.div_dvd_of_dvd dv) (by rwa [eq])
  rw [two_mul]
  exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

def narrow (M H k j : ℕ) := (lower (M-j) H).filter fun d => k/128<d

theorem narrow_spec (past : J<M) (thin : J≤k/128)
    (hj : j∈Icc 1 J) (hd : d∈narrow M H k j) :
    k/128<d ∧ d≤H ∧ Near M J d ∧ d*depthAt M d=M-j := by
  obtain ⟨l,hi⟩ := mem_Icc.mp hj
  obtain ⟨lowered,outer⟩ := mem_filter.mp hd
  obtain ⟨dc,dv,wide⟩ := mem_filter.mp lowered
  have eq := Nat.mul_div_cancel' dv
  have left := show M≤d*((M-j)/d)+J by omega
  have right := show d*((M-j)/d)<M by omega
  have w := thin.trans_lt outer
  have e := at_most_one w left right
  exact ⟨outer,(mem_Icc.mp dc).2,⟨w,by rwa [e],by rwa [e],by rwa [e]⟩,by rwa [e]⟩

theorem large_pairs (past : J<M) (thin : J≤k/128) (scale : M≤(A*k)*(A*k))
    (pos : 0<A) (H : ℕ) :
    (∑ j∈Icc 1 J, (narrow M H k j).card) ≤
      H/move A + 1 + move A*(fall A*(2*J)) := by
  let s := Icc 1 J
  let f := narrow M H k
  have dis : Set.PairwiseDisjoint (s : Set ℕ) f := by
    intro i hi j hj neq
    apply disjoint_left.mpr
    intro u ui uj
    have a := (narrow_spec past thin hi ui).2.2.2
    have b := (narrow_spec past thin hj uj).2.2.2
    have x := (mem_Icc.mp hi).2
    have y := (mem_Icc.mp hj).2
    omega
  rw [←card_biUnion dis]
  apply packing scale _ _ pos
  · intro x hx
    obtain ⟨j,hj,p⟩ := mem_biUnion.mp hx
    have v := narrow_spec past thin hj p
    exact ⟨v.1,v.2.2.1⟩
  intro x hx
  obtain ⟨j,hj,p⟩ := mem_biUnion.mp hx
  exact (narrow_spec past thin hj p).2.1

end Window.Beyond

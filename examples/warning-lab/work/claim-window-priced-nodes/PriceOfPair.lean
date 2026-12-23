import Touching
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s S : Finset ℕ} {i j B n base : ℕ} {F : R[X]}

theorem radius_mono (sub : S ⊆ s) (i : ℕ) : radius S i≤radius s i := by
  apply Finset.sup_le
  intro j hj
  exact reach le_rfl (mem_erase.mpr ⟨(mem_erase.mp hj).1,sub (mem_of_mem_erase hj)⟩)

theorem Record.in_subcell (h : Record F s (radius s)) (sub : S ⊆ s)
    (hi : i∈S) (allow : rent s i+radius S i≤B)
    (member : n ∈ slices F s B base i) : n≡i [MOD 2^radius S i] := by
  have hx := (in_cell.mp member).2
  have v := h.center (sub hi) B
  have a : radius S i ≤ lengths s B i := by unfold lengths;omega
  exact (hx.of_dvd (Nat.pow_dvd_pow _ a)).trans
    (v.of_dvd (Nat.pow_dvd_pow _ (radius_mono sub _)))

theorem Record.sub_disjoint (h : Record F s (radius s)) (sub : S ⊆ s)
    (allow : ∀ i ∈ S, rent s i+radius S i≤B) (base : ℕ) :
    (S : Set ℕ).PairwiseDisjoint (slices F s B base) := by
  rw [pairwiseDisjoint_iff]
  rintro i hi j hj ⟨n,hn⟩
  obtain ⟨p,q⟩ := mem_inter.mp hn
  exact no_shared hi hj le_rfl le_rfl
    (h.in_subcell sub hi (allow i hi) p) (h.in_subcell sub hj (allow j hj) q)

theorem Record.together (h : Record F s (radius s)) (hi : i∈s) (hj : j∈s)
    (ne : i≠j) (eq : lengths s B i=common i j) (eq' : lengths s B j=common i j)
    (base : ℕ) :
    slices F s B base j=slices F s B base i := by
  have di := reach (le_refl (radius s i)) (mem_erase.mpr ⟨Ne.symm ne,hj⟩)
  have dj := reach (le_refl (radius s j)) (mem_erase.mpr ⟨ne,hi⟩)
  rw [common_symm j i] at dj
  have a := (h.center hi B).of_dvd (Nat.pow_dvd_pow 2 (by omega : common i j≤radius s i))
  have b := (h.center hj B).of_dvd (Nat.pow_dvd_pow 2 (by omega : common i j≤radius s j))
  have v := (a.trans ((pair_iff ne _).mpr le_rfl)).trans b.symm
  ext n
  rw [slices,slices,in_cell,in_cell,eq,eq']
  exact and_congr_right (fun _ => ⟨fun z => z.trans v.symm,fun z => z.trans v⟩)

theorem Record.pair_price (h : Record F s (radius s))
    (hi : i∈s) (hj : j∈s) (ne : i≠j) (room : Room s B)
    (eq : lengths s B i=common i j) (eq' : lengths s B j=common i j)
    (rest : ∀ k ∈ s.erase j, rent s k+radius (s.erase j) k≤B)
    (floor : ∀ k∈s, base≤rent s k) :
    (matchesAt F (B-base) B).card + 2^(rent s j-base) = volume s base := by
  let C := slices F s B base
  have merge : s.biUnion C = (s.erase j).biUnion C := by
    have same : C j=C i := h.together hi hj ne eq eq' base
    have sub : C i ⊆ (s.erase j).biUnion C :=
      subset_biUnion_of_mem _ (mem_erase.mpr ⟨ne,hi⟩)
    calc
      _ = (insert j (s.erase j)).biUnion C := by rw [insert_erase hj]
      _ = _ := by rw [biUnion_insert,same,union_eq_right.mpr sub]
  rw [h.touch_union ⟨i,hi⟩ room,merge,card_biUnion (h.sub_disjoint (erase_subset _ _) rest base)]
  have total : (∑ k ∈ s, (C k).card)=volume s base :=
    sum_cells _ floor (fun _ ha => room.enough ha) (fun k => address F s (radius s) k B)
  have num : (C j).card=2^(rent s j-base) := by
    have := room.enough hj
    have := floor j hj
    rw [show C j=cylinder (B-base) (B-rent s j) (address F s (radius s) j B) from rfl,
        cylinder_size _ (by omega),show B-base-(B-rent s j)=rent s j-base by omega]
  rw [←num,←total,add_comm]
  exact Finset.add_sum_erase s (fun z => (C z).card) hj

end Window.Addresses

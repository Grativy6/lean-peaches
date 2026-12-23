import CellSize
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {B i j base : ℕ} {F : R[X]}

def threshold (s : Finset ℕ) := s.sup (fun i => rent s i+radius s i)

theorem to_top (hi : i∈s) : rent s i+radius s i≤threshold s :=
  Finset.le_sup (f:=fun i => rent s i+radius s i) hi

theorem top_room (h : threshold s≤B+1) : Room s B := by
  intro i hi j hj
  have z := reach (le_refl (radius s i)) hj
  have := (to_top hi).trans h
  omega

theorem overlap (pos : s.Nonempty) (hit : B<threshold s) :
    ∃ i∈s, ∃ j∈s.erase i, lengths s B i≤common i j := by
  obtain ⟨a,ha,eq⟩ := Finset.exists_mem_eq_sup s pos (fun i => rent s i+radius s i)
  unfold threshold at hit
  rw [eq] at hit
  have f : (s.erase a).Nonempty := by
    by_contra! empty
    rw [radius,rent,empty,sum_empty,sup_empty] at hit
    simp at hit
  obtain ⟨j,hj,close⟩ := Finset.exists_mem_eq_sup _ f (fun j => common a j+1)
  refine ⟨a,ha,j,hj,?_⟩
  rw [radius,close] at hit
  unfold lengths;omega

theorem double_booked (pos : s.Nonempty) (hit : B<threshold s)
    (floor : ∀ i∈s, base≤rent s i) (addr : ℕ → ℕ)
    (own : ∀ i∈s, addr i ≡ i [MOD 2^(radius s i)]) :
    ∃ i∈s, ∃ j∈s.erase i, ∃ n,
      n∈cylinder (B-base) (lengths s B i) (addr i) ∧
      n∈cylinder (B-base) (lengths s B j) (addr j) := by
  obtain ⟨i,hi,j,hj,e⟩ := overlap pos hit
  have hji := (mem_erase.mp hj).1
  have hj' := mem_of_mem_erase hj
  have i' := floor i hi
  have j' := floor j hj'
  let n := addr j%2^(B-base)
  have small : n < 2^(B-base) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have v : n≡addr j [MOD 2^(B-base)] := Nat.mod_mod _ _
  have m := reach (le_refl (radius s i)) hj
  have r := reach (le_refl (radius s j)) (mem_erase.mpr ⟨Ne.symm hji,hi⟩)
  rw [common_symm j i] at r
  have pair : i≡j [MOD 2^lengths s B i] := (pair_iff (Ne.symm hji) _).mpr e
  refine ⟨i,hi,j,hj,n,in_cell.mpr ⟨small,?_⟩,in_cell.mpr ⟨small,?_⟩⟩
  · have u : n≡addr j [MOD 2^lengths s B i] :=
      v.of_dvd (Nat.pow_dvd_pow _ (by unfold lengths;omega))
    exact ((u.trans ((own j hj').of_dvd (Nat.pow_dvd_pow _ (by omega)))).trans pair.symm).trans
      ((own i hi).symm.of_dvd (Nat.pow_dvd_pow _ (by omega)))
  · exact v.of_dvd (Nat.pow_dvd_pow _ (by unfold lengths;omega))

theorem strictly_fewer (C : ℕ → Finset ℕ)
    (hi : i∈s) (hj : j∈s.erase i) (same : ∃ n, n∈C i ∧ n∈C j) :
    (s.biUnion C).card < ∑ j∈s, (C j).card := by
  obtain ⟨n,h,g⟩ := same
  have common : (C i ∩ (s.erase i).biUnion C).Nonempty :=
    ⟨n,mem_inter.mpr ⟨h,mem_biUnion.mpr ⟨j,hj,g⟩⟩⟩
  have e : s.biUnion C = C i ∪ (s.erase i).biUnion C := by
    rw [←biUnion_insert,insert_erase hi]
  rw [e,←add_sum_erase _ _ hi]
  have u : ((s.erase i).biUnion C).card≤∑ j∈s.erase i, (C j).card := card_biUnion_le
  have := card_pos.mpr common
  have := card_union_add_card_inter (C i) ((s.erase i).biUnion C)
  omega


end Window.Addresses

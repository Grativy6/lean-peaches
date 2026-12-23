import FirstStable
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {i j B x : ℕ} {w : ℕ → R} {F : R[X]}

theorem neighbor_term (h : Room s B) (hi : i∈s) (hj : j∈s) (ne : i≠j)
    (same : x≡i [MOD 2^lengths s B i])
    (pay : (2:R)^radius s j∣w j) :
    (2:R)^B∣w j*(withoutNode s j).eval (x:R) := by
  have a : i∈s.erase j := mem_erase.mpr ⟨ne,hi⟩
  have b : j∈s.erase i := mem_erase.mpr ⟨Ne.symm ne,hj⟩
  have pair := dvd_trans (dvd_mul_left _ _) (reaches (le_refl (radius s j)) a _ pay)
  rw [←neg_sub (i:R) j,neg_dvd] at pair
  have part : (∏ k∈(s.erase i).erase j, ((i:R)-k)) ∣
      (rootsAt ((s.erase i).erase j)).eval (x:R) :=
    neighbor_pay x fun _ hk =>
      h.member hi (mem_of_mem_erase hk) _ ((cast_same ..).mpr same)
  have v : differences s i∣w j*(rootsAt ((s.erase i).erase j)).eval (x:R) := by
    rw [differences,←mul_prod_erase _ _ b,erase_right_comm]
    rw [erase_right_comm] at part
    exact mul_dvd_mul pair part
  have l : (withoutNode s j).eval (x:R) = ((x:R)-i)*(rootsAt ((s.erase i).erase j)).eval (x:R) := by
    change (rootsAt (s.erase j)).eval _=_
    rw [remove_one a,erase_right_comm];rfl
  have e : lengths s B i+rent s i=B := Nat.sub_add_cancel (h.enough hi)
  rw [l,mul_left_comm,←e,pow_add]
  exact mul_dvd_mul ((cast_same ..).mpr same) (dvd_trans (rent_exact s i).1 v)

theorem Record.touch (h : Record F s (radius s)) (room : Room s B)
    (hi : i∈s) (low : B≤rent s i+radius s i)
    (same : x≡i [MOD 2^lengths s B i]) : Passes F B x := by
  obtain ⟨w,W,E⟩ := formula h.mono h.deg ⟨_,hi⟩ h.pay
  rw [Passes,E,eval_add,adjust,eval_finsetSum]
  apply dvd_add (pays_factor room hi same)
  apply Finset.dvd_sum
  intro j hj
  rw [eval_mul,eval_C]
  by_cases eq : i=j
  · subst j
    exact room.recover hi same hi _ (dvd_trans
      (pow_dvd_pow _ (show lengths s B i≤radius s i by unfold lengths;omega)) (W i hi))
  exact neighbor_term room hi hj eq same (W j hj)

theorem Record.touch_iff (h : Record F s (radius s)) (pos : s.Nonempty)
    (room : Room s B) (x : ℕ) :
    Passes F B x ↔ ∃ i∈s, answer F s (radius s) B i x := by
  refine ⟨h.whole pos (fun _ hi => room.enough hi),?_⟩
  rintro ⟨i,hi,hx⟩
  rcases le_total (rent s i+radius s i) B with le|le
  · exact (h.within hi le (h.owns hi le hx)).mpr hx
  have d : lengths s B i≤radius s i := by unfold lengths;omega
  exact h.touch room hi le ((show x≡_ [MOD 2^lengths s B i] from hx).trans
    ((h.center hi B).of_dvd (Nat.pow_dvd_pow _ d)))

def slices (F : R[X]) (s : Finset ℕ) (B base i : ℕ) :=
  cylinder (B-base) (lengths s B i) (address F s (radius s) i B)

theorem Record.touch_union (h : Record F s (radius s)) (pos : s.Nonempty)
    (room : Room s B) (base : ℕ) :
    matchesAt F (B-base) B=s.biUnion (slices F s B base) := by
  ext n
  simp only [is_match,h.touch_iff pos room,slices,mem_biUnion,in_cell,answer]
  grind

end Window.Addresses

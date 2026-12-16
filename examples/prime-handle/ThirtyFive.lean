import Address

/-! How small can the last reading be if the target is ambiguous?
No row bound or finite enumeration of possible inputs. -/
namespace PrimeWorkshop.Handle

def five : Case := ⟨8,5,35,by norm_num [target],by decide⟩
def sevenCase : Case := ⟨10,7,35,by norm_num [target],by decide⟩

theorem pair35 :
    card five = (35,3) ∧ card sevenCase = (35,3) ∧
    current five = 35 ∧ current sevenCase = 35 ∧
    prior five = 7 ∧ prior sevenCase = 5 ∧ five.p ≠ sevenCase.p := by decide +kernel

theorem divides (x : Case) : x.p ∣ current x :=
  Nat.dvd_gcd x.hit (edge x.ok).2

theorem positive (x : Case) : 0 < current x := by
  obtain ⟨_,lo,step⟩ := x.ok
  exact Nat.gcd_pos_of_pos_right _ (Nat.choose_pos (by unfold ask gap;omega))

variable {x y : Case}

theorem fits_row (e : current x = current y) : y.p ≤ x.n := by
  have d := divides y
  rw [← e] at d
  have le := x.ok.2
  exact Frontier.bound (i:=ask x) y.ok.1 (by unfold ask gap;omega)
    (d.trans (Nat.gcd_dvd_right ..))

theorem five_seven (e : current x = current y) (lt : x.p < y.p) :
    5 ≤ x.p ∧ 7 ≤ y.p := by
  have hx := x.ok.2
  have hy := fits_row e
  have pf : y.p ≠ 4 := by
    intro h
    exact (by norm_num : ¬Nat.Prime 4) (h ▸ y.ok.1)
  have sf : y.p ≠ 6 := by
    intro h
    exact (by norm_num : ¬Nat.Prime 6) (h ▸ y.ok.1)
  have fx : x.p ≠ 4 := by
    intro h
    exact (by norm_num : ¬Nat.Prime 4) (h ▸ x.ok.1)
  omega

theorem lower35 (e : current x = current y) (lt : x.p < y.p) : 35 ≤ current x := by
  have not_dvd : ¬x.p ∣ y.p := fun d =>
    lt.ne (((y.ok.1.dvd_iff_eq x.ok.1.ne_one).mp d).symm)
  have cop := x.ok.1.coprime_iff_not_dvd.mpr not_dvd
  have both := cop.mul_dvd_of_dvd_of_dvd (divides x) (by rw [e];exact divides y)
  obtain ⟨a,b⟩ := five_seven e lt
  exact (Nat.mul_le_mul a b).trans (Nat.le_of_dvd (positive x) both)

theorem first_ambiguity :
    IsLeast {z : ℕ | ∃ x y : Case, current x = z ∧ current y = z ∧ x.p ≠ y.p} 35 := by
  obtain ⟨_,_,a,b,_,_,ne⟩ := pair35
  refine ⟨⟨five,sevenCase,a,b,ne⟩,?_⟩
  rintro z ⟨l,r,hl,hr,diff⟩
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact (lower35 (hl.trans hr.symm) lt).trans_eq hl
  exact (lower35 (hr.trans hl.symm) gt).trans_eq hr

theorem under35 (e : current x = current y) (small : current x < 35) : x.p = y.p :=
  Classical.byContradiction fun h => small.not_ge (first_ambiguity.2 ⟨x,y,rfl,e.symm,h⟩)

#print axioms first_ambiguity

end PrimeWorkshop.Handle

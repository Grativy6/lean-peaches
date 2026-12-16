import Realize

namespace PrimeWorkshop.Handle

def row20 : Case := ⟨20,11,2431,by norm_num [target],by decide⟩
def row22 : Case := ⟨22,13,2431,by norm_num [target],by decide⟩
def row26 : Case := ⟨26,17,2431,by norm_num [target],by decide⟩

theorem trio :
    (gap row20,prior row20,current row20) = (9,221,2431) ∧
    (gap row22,prior row22,current row22) = (9,187,2431) ∧
    (gap row26,prior row26,current row26) = (9,143,2431) := by decide +kernel

theorem teen {p : ℕ} (pp : p.Prime) (h : 5 ≤ p) :
    p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ 17 ≤ p := by
  by_cases a : 17 ≤ p
  · exact .inr (.inr (.inr (.inr a)))
  have proof : ∀ j : Fin 17, j.val.Prime → 5 ≤ j.val →
      j.val = 5 ∨ j.val = 7 ∨ j.val = 11 ∨ j.val = 13 ∨ 17 ≤ j.val := by decide +kernel
  exact proof ⟨p,by omega⟩ pp h

variable {x y z : Case}

theorem minimum_trio (xy : current x = current y) (yz : current y = current z)
    (a : x.p < y.p) (b : y.p < z.p) : 11 ≤ x.p ∧ 13 ≤ y.p ∧ 17 ≤ z.p := by
  have w := fits_row (xy.trans yz)
  have top := x.ok.2
  have lo := (five_seven xy a).1
  have ex := teen x.ok.1 lo
  have ey := teen y.ok.1 (by omega)
  have ez := teen z.ok.1 (by omega)
  omega

theorem first_three_reading :
    IsLeast {v : ℕ | ∃ x y z : Case, x.p < y.p ∧ y.p < z.p ∧
      current x = v ∧ current y = v ∧ current z = v} 2431 := by
  refine ⟨⟨row20,row22,row26,by decide,by decide,by decide +kernel,
    by decide +kernel,by decide +kernel⟩,?_⟩
  rintro v ⟨x,y,z,a,b,r,s,t⟩
  have xy := r.trans s.symm
  have yz := s.trans t.symm
  obtain ⟨lx,ly,lz⟩ := minimum_trio xy yz a b
  have cop (i j : Case) (lt : i.p < j.p) : i.p.Coprime j.p :=
    i.ok.1.coprime_iff_not_dvd.mpr fun dvd =>
      lt.ne (((j.ok.1.dvd_iff_eq i.ok.1.ne_one).mp dvd).symm)
  have triple := (cop x y a).mul_dvd_of_dvd_of_dvd (divides x) (by rw [xy];exact divides y)
  have pair := (cop x z (a.trans b)).mul_left (cop y z b)
  have dv := pair.mul_dvd_of_dvd_of_dvd triple (by rw [xy,yz];exact divides z)
  exact ((Nat.mul_le_mul (Nat.mul_le_mul lx ly) lz).trans
    (Nat.le_of_dvd (positive x) dv)).trans_eq r

theorem first_three_gap :
    IsLeast {d : ℕ | ∃ x y z : Case, x.p < y.p ∧ y.p < z.p ∧
      current x = current y ∧ current y = current z ∧
      gap x = d ∧ gap y = d ∧ gap z = d} 9 := by
  refine ⟨⟨row20,row22,row26,by decide,by decide,by decide +kernel,by decide +kernel,
    rfl,rfl,rfl⟩,?_⟩
  rintro d ⟨x,y,z,a,b,xy,yz,r,s,t⟩
  have lower := minimum_trio xy yz a b
  have step1 := far xy a
  have step2 := far yz b
  have upper := fits_row (xy.trans yz)
  have hx := x.ok.2
  have hy := y.ok.2
  have hz := z.ok.2
  unfold gap at r s t
  omega

#print axioms first_three_reading
#print axioms first_three_gap

end PrimeWorkshop.Handle

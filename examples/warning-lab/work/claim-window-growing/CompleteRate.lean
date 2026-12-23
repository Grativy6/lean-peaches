import SharedBudget

namespace Window.Growing
open Window.K Window.Warning Window.Meters

variable {k m t a h b i : ℕ}

theorem same_exponent (hm : Odd m) (j : ℕ) :
    2^(b+m.totient*j) ≡ 2^b [MOD m] := by
  have r := ((Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hm)).pow j).mul_left (2^b)
  rwa [←pow_mul,one_pow,mul_one,←pow_add] at r

theorem all_needed (hm : Odd m) (pos : 0<t) (law : Always k m t a h) :
    ∀ b, t∣b → Attainable k m b := by
  obtain ⟨C,B,law⟩ := law
  intro b step
  let d := m.totient*(t*B)
  have full := Nat.le_mul_of_pos_left (t*B) (Nat.totient_pos.mpr hm.pos)
  have first := Nat.le_mul_of_pos_left B pos
  have div : t∣d := dvd_mul_of_dvd_right (dvd_mul_right t B) _
  obtain ⟨n,_,_,_,_,_,e,_⟩ := law (b+d) (by unfold d;omega) (dvd_add step div) 0 0
    (Nat.zero_le _)
  refine ⟨n,?_⟩
  rw [pow_zero,one_mul] at e
  exact e.trans (same_exponent hm (t*B))

def Available (k m t : ℕ) :=
  ∀ i<m.totient, ∃ r<cycle k m, ways r k ≡ 2^(t*i) [MOD m]

theorem one_period (hm : Odd m) :
    (∀ b, t∣b → Attainable k m b) ↔ Available k m t := by
  constructor
  · intro law i _
    exact (finite_test hm).mp (law (t*i) (dvd_mul_right t i))
  · intro ok b step
    obtain ⟨i,rfl⟩ := step
    have s := (finite_test hm).mpr (ok (i%m.totient)
      (Nat.mod_lt _ (Nat.totient_pos.mpr hm.pos)))
    have e := same_exponent (b:=t*(i%m.totient)) hm (t*(i/m.totient))
    rw [show t*(i%m.totient)+m.totient*(t*(i/m.totient))=t*i by
      rw [mul_left_comm m.totient t,←mul_add,Nat.mod_add_div]] at e
    exact (periodic_exponents e).mpr s

-- Even the rate zero requires agreement for the empty two-ended view.
theorem classification (hk : 0<k) (hm : Odd m) (pos : 0<t) (den : 0<h) :
    Always k m t a h ↔ a*k≤h ∧ Available k m t := by
  constructor
  · intro law
    refine ⟨le_of_not_gt fun fast => ?_,(one_period hm).mp (all_needed hm pos law)⟩
    by_cases one : k=1
    · subst k
      exact one_too_fast hm.pos pos den fast law
    exact above_rate (by omega : 2≤k) pos den fast law
  · exact fun p => all_residues_rate hk hm ((one_period hm).mpr p.2) den p.1

theorem standard_rate (hk : 0<k) (hm : Odd m) (den : 0<h) :
    Always k m m.totient a h ↔ a*k≤h :=
  exact_rate hk hm (Nat.totient_pos.mpr hm.pos)
    (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hm)) den

-- Executable test. It uses only finite arithmetic. Reducing the power
-- by modular exponentiation is optional for this mathematical specification.
def canRead (k m t : ℕ) :=
  (List.range m.totient).all fun i =>
    (List.range (cycle k m)).any fun r => ((along r k).2%m == 2^(t*i)%m)

theorem canRead_iff (k m t : ℕ) : canRead k m t=true ↔ Available k m t := by
  simp only [canRead,List.all_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq,
    along_exact,Available,Nat.ModEq]

theorem decide_rate (hk : 0<k) (hm : Odd m) (pos : 0<t) (den : 0<h) :
    Always k m t a h ↔ (decide (a*k≤h) && canRead k m t)=true := by
  rw [classification hk hm pos den,Bool.and_eq_true,decide_eq_true_eq,canRead_iff]

end Window.Growing

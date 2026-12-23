import AllSigns
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

open Window.Warning.Lift

def Shapes (s r c d p : ℕ) :=
     (s=1 ∧ c=1 ∧ d=2 ∧ r=1) ∨
     (s=6 ∧ c=6 ∧ d=7 ∧ p=31) ∨
     (s=9 ∧ c=9 ∧ d=10 ∧ p=17) ∨
     (s=11 ∧ c=11 ∧ d=12 ∧ p=31) ∨
     (s=14 ∧ c=14 ∧ d=15 ∧ p=8191) ∨
     (s=15 ∧ c=15 ∧ d=16 ∧ (p=43 ∨ p=127)) ∨
     (s=13 ∧ c=77 ∧ d=2 ∧ p=19)

theorem to_prime {z : ℕ} (hp : p.Prime) (hz : z.Prime) (dv : p∣z) : p=z :=
  ((Nat.dvd_prime hz).mp dv).resolve_left hp.ne_one

theorem decode {s : ℕ} (hp : p.Prime) (ok : rowOK s r c d=true)
    (dv : p∣rest c d) : Shapes s r c d p := by
  simp only [rowOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  have prime (m : ℕ) (e : rest c d=m) (h : m.Prime) : p=m :=
    to_prime hp h (e ▸ dv)
  have rest31 (e : rest c d=31) := prime 31 e (by decide)
  have rest17 (e : rest c d=17) := prime 17 e (by decide)
  have rest19 (e : rest c d=19) := prime 19 e (by decide)
  have rest8191 (e : rest c d=8191) := prime 8191 e (by norm_num)
  have rest5461 (e : rest c d=5461) : p=43 ∨ p=127 := by
    have u : p∣5461 := e ▸ dv
    exact (hp.dvd_mul (m:=43) (n:=127) |>.mp u).imp (to_prime hp (by decide)) (to_prime hp (by decide))
  have no : rest c d≠1 := fun eq => hp.not_dvd_one (eq ▸ dv)
  unfold Shapes
  rcases ok with ((((((h|h)|h)|h)|h)|h)|h)|h
  · exact (no h).elim
  · exact Or.inl ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
  · exact Or.inr (Or.inl ⟨h.1.1.1,h.1.1.2,h.1.2,rest31 h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1.1.1,h.1.1.2,h.1.2,rest17 h.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1,h.1.1.2,h.1.2,rest31 h.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1,h.1.1.2,h.1.2,rest8191 h.2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h.1.1.1,h.1.1.2,h.1.2,rest5461 h.2⟩)))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr ⟨h.1.1.1,h.1.1.2,h.1.2,rest19 h.2⟩)))))

theorem seven (s : Window.Inside.Split n 16 b c d)
    (hp : Stem p b) (hi : 16<p) (lo : 16<n) (e : ways n 16=2^b) :
    Shapes (n%16) (n%6435) c d p := by
  have u : c∣720720 := constants.1 ▸ s.left
  have v : d∣1680 := constants.2 ▸ s.right
  have cdiv : c∣n := by obtain ⟨x,_,ex⟩ := s.low;exact ⟨x,ex.symm⟩
  have ddiv : d∣n+1 := by obtain ⟨x,_,ex⟩ := s.high;exact ⟨x,ex.symm⟩
  have co : c.Coprime d :=
    Nat.Coprime.of_dvd cdiv ddiv (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  have odd := hp.odd (by omega)
  have z : n ≡ n%16 [MOD 16] := (Nat.mod_modEq ..).symm
  have t : n ≡ n%6435 [MOD 6435] := (Nat.mod_modEq ..).symm
  have a := among z t odd u s.low
  have f := among (z.add_right 1) (t.add_right 1) odd (v.trans (by decide)) s.high
  have li : n%16 ∈ readBack (shadow (n%6435)) := by
    rw [←ten lo odd e]
    exact listed (branch 4 n)
  have A := List.all_eq_true.mp (every (Nat.mod_lt n (by decide : 0<6435))) _ li
  have B := List.all_eq_true.mp A _ a
  have C := List.all_eq_true.mp B _ f
  rw [passes,ite_eq_left (show c∣720720 ∧ d∣1680 ∧ c.gcd d=1 from ⟨u,v,co⟩)] at C
  exact decode hp.1 C (shared s hp hi e)

end Window.Signs

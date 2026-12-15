import Eleven

/-! What does the reader lose if the list of admitted sources grows? -/
namespace PrimeWorkshop.Eleven
open legendreSym
variable (p : ℕ) [Fact p.Prime]

def SameRaw (d e : ℤ) := ∀ x : ℤ, count p d x = count p e x
def SameAligned (d e : ℤ) := ∀ u : ℤ, count p d (d*u) = count p e (e*u)

theorem scale {d : ℤ} (unit : legendreSym p d ≠ 0) (u : ℤ) :
    count p d (d*u) - 1 = legendreSym p d * legendreSym p (rhs 1 u) := by
  have sq : legendreSym p (d^2) = 1 :=
    legendreSym.sq_one' p (mt (legendreSym.eq_zero_iff p _).mpr unit)
  have step : rhs d (d*u) = d^2*(d*rhs 1 u) := by unfold rhs; ring
  simp only [count,step,legendreSym.mul,sq,one_mul,add_sub_cancel_right]

theorem same_class (hp : 7≤p) {d e : ℤ}
    (hd : legendreSym p d ≠ 0) (he : legendreSym p e ≠ 0) :
    SameAligned p d e ↔ legendreSym p d = legendreSym p e := by
  constructor
  · intro h
    have nz : legendreSym p (rhs 1 2) ≠ 0 := by
      rw [show rhs 1 2=6 by decide]
      exact small p (a:=6) (by decide) (by omega)
    apply mul_right_cancel₀ nz
    rw [←scale p hd, ←scale p he,h 2]
  · intro eq u
    suffices count p d (d*u) - 1 = count p e (e*u) - 1 by omega
    rw [scale p hd,scale p he,eq]

theorem raw_flip (d : ℤ) : SameRaw p d (-d) := by
  intro x
  simp [count,rhs]

theorem raw_sign {d e : ℤ}
    (hd : legendreSym p d ≠ 0) (hr : SameRaw p d e) :
    (e : ZMod p) = (d : ZMod p) ∨ (e : ZMod p) = -(d : ZMod p) := by
  have h : legendreSym p (rhs e d) = 0 := by
    have one : rhs d d = 0 := by unfold rhs; ring
    have turn := hr d
    rw [count,count,one,legendreSym.at_zero] at turn
    omega
  have zero := (legendreSym.eq_zero_iff p _).mp h
  have nz := mt (legendreSym.eq_zero_iff p d).mpr hd
  have factored : (d:ZMod p)*((d:ZMod p)-e)*((d:ZMod p)+e) = 0 := by
    unfold rhs at zero
    push_cast at zero
    rw [←zero]
    ring
  rcases mul_eq_zero.mp factored with prod|neg
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left nz)).symm
  · exact Or.inr (eq_neg_of_add_eq_zero_right neg)

/-- A complete raw list suffices at 1 mod 4. -/
theorem raw_suffices (hp : 7≤p) (cls : p%4=1) {d e : ℤ}
    (hd : legendreSym p d ≠ 0) (he : legendreSym p e ≠ 0) (h : SameRaw p d e) :
    SameAligned p d e := by
  apply (same_class p hp hd he).mpr
  rcases raw_sign p hd h with same|opposite
  · unfold legendreSym;rw [same]
  · have e' : legendreSym p e = legendreSym p (-d) := by
      simp only [legendreSym,Int.cast_neg,opposite]
    rw [e',legendreSym.at_neg (by omega : p ≠ 2),ZMod.χ₄_nat_one_mod_four cls,one_mul]

/-- With any nonzero d admitted, the sign of the coordinate can matter. -/
theorem raw_fails (hp : 7≤p) (cls : p%4=3) {d : ℤ}
    (hd : legendreSym p d ≠ 0) : SameRaw p d (-d) ∧ ¬ SameAligned p d (-d) := by
  have h : legendreSym p (-d) = -legendreSym p d := by
    rw [legendreSym.at_neg (by omega : p ≠ 2),ZMod.χ₄_nat_three_mod_four cls,neg_one_mul]
  have hn : legendreSym p (-d) ≠ 0 := by omega
  rw [same_class p hp hd hn,h]
  exact ⟨raw_flip p d, by omega⟩

theorem lucky (hp : 7≤p) : count p 5 11 = count p 5 (5*11) := by
  have s := aligned p hp 11
  obtain ⟨a,b⟩ := at_eleven p hp
  have nz : legendreSym p 5 ≠ 0 := small p (a:=5) (by decide) (by omega)
  have sq := legendreSym.sq_one p (mt (legendreSym.eq_zero_iff p 5).mpr nz)
  rw [a,add_sub_cancel_right,←mul_assoc,←pow_two,sq,one_mul] at s
  omega

section Controls
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem orientation_edit : count 17 5 3 = 0 ∧ count 17 5 (5*3) = 2 := by
  norm_num [count,rhs]

theorem third_sheet : SameRaw 7 2 5 ∧ ¬ SameAligned 7 2 5 := by
  constructor
  · intro x
    unfold count legendreSym rhs
    push_cast
    have q : (4:ZMod 7) = 25 := by decide
    rw [q]
  · intro eq
    have h := eq 2
    norm_num [count,rhs] at h
end Controls

#print axioms scale
#print axioms same_class
#print axioms raw_flip
#print axioms raw_sign
#print axioms raw_suffices
#print axioms raw_fails
#print axioms lucky
#print axioms orientation_edit
#print axioms third_sheet
end PrimeWorkshop.Eleven

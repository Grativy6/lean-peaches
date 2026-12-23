import LeadingZeros

noncomputable section
namespace Stripes.Left
open Center Slide Expansion SquareTest Seven

variable {m b t a i z u r s w : ℕ}

def prefixValue (m r t : ℕ) := t / 2^(m-r)

def strip (m t w r : ℕ) :=
  128*w ≤ prefixValue m 10 t ∧ prefixValue m 10 t < 128*w+r

def front (m t : ℕ) :=
  Odd t ∧ (strip m t 1 5 ∨ strip m t 2 10 ∨ strip m t 3 14)

/-- Every possible failure needs to be in one of these sets. -/
def openCase (m t : ℕ) :=
  front m t ∨ zeros m t 4 9 ∨ ∃ s, 5 ≤ s ∧ s ≤ m.log2 ∧ zeros m t s (s+6)

theorem sharp_ratio (tr : Trace m 2 b t a i z u) (base : r ≤ i) :
    2^r*u < (r+1)*t := by
  have small := tr.size.trans_le (Nat.mul_le_mul_right t (size_zero_one tr.small))
  apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
  calc
    _ = 2^r*(2^i*u) := by ring
    _ < 2^r*((i+1)*t) := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos r)
    _ = (i+1)*2^r*t := by ring
    _ ≤ (r+1)*2^i*t := Nat.mul_le_mul_right t (ratio base)
    _ = _ := by ring

theorem strip_form (late : 28 ≤ m) (t w r : ℕ) :
    strip m t w r ↔ 2^(m-3)*w ≤ t ∧ t < 2^(m-3)*w+r*2^(m-10) := by
  have step : 2^(m-3) = 2^(m-10)*128 := by
    rw [show (128:ℕ)=2^7 by decide,← pow_add,show m-10+7=m-3 by omega]
  rw [strip,prefixValue,Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
    Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),step]
  ring_nf

theorem first_strip (tr : Trace m 2 b t a i z u) (base : 8 ≤ i)
    (fit : t ≤ extent m 2) (eq : i.log2=3) : front m t := by
  have late := tr.late
  have parity : Odd t := by
    apply Nat.not_even_iff_odd.mp
    intro even
    have price := (tr.block_digits (by omega) fit
      (by simpa [even_iff_two_dvd] using even : 2^1 ∣ t)).1
    omega
  obtain ⟨w,_,form,_,info⟩ := tr.sample (by omega) fit
  have lo := info.pos
  have hi := info.maxBlock
  rw [eq] at form hi
  have bound := sharp_ratio tr base
  have step : 2^(m-3)=128*2^(m-10) := by
    rw [show (128:ℕ)=2^7 by decide,← pow_add,show 7+(m-10)=m-3 by omega]
  rw [front,strip_form late,strip_form late,strip_form late]
  refine ⟨parity,?_⟩
  rcases (show w=1 ∨ w=2 ∨ w=3 by omega) with rfl|rfl|rfl <;> omega

theorem second_strip (tr : Trace m 2 b t a i z u) (base : 8 ≤ i)
    (fit : t ≤ extent m 2) (eq : i.log2=4) : zeros m t 4 9 := by
  have late := tr.late
  have enough := Nat.log2_self_le (by omega : i≠0)
  rw [eq] at enough
  obtain ⟨w,_,form,_,info⟩ := tr.sample (by omega) fit
  have hi := info.maxBlock
  rw [eq] at form hi
  have bound := sharp_ratio tr enough
  have step : 2^(m-4)=512*2^(m-4-9) := by
    rw [show (512:ℕ)=2^9 by decide,← pow_add,show 9+(m-4-9)=m-4 by omega]
  have last := Nat.mul_le_mul_left (2^(m-4)) (show w ≤ 7 by omega)
  have small : u < 2^(m-4-9) := by omega
  rw [zeros,form,add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  exact small

theorem later_strip (win : WindowAt m 2 t s) (large : 5 ≤ s) :
    zeros m t s (s+6) := by
  have rate (p : ℕ) (lo : 5 ≤ p) : 3*p+6 ≤ 2^p := by
    induction p,lo using Nat.le_induction with
    | base => decide
    | succ p _ ih => rw [pow_succ];omega
  have := rate _ large
  exact win.edge.trans_le (Nat.pow_le_pow_right (by decide)
    (by omega : m+s-2^s ≤ m-s-(s+6)))

theorem must_open (late : 28 ≤ m) (fit : t ≤ 2^(m-1)) (loss : ¬Full m t) :
    openCase m t := by
  by_contra no
  have lim : t ≤ extent m 2 := by rwa [half_range late]
  have both (b : ℕ) (small : b ≤ 1) :
      (Window.Roots.places (row b m t)).card = row b m t := by
    by_contra failed
    obtain ⟨a,i,z,u,d,tr,base,_⟩ := loss_above late small fit failed
    have start := (Nat.le_log2 (by omega : i≠0)).mpr (by omega : 2^3 ≤ i)
    have win := tr.window (by omega) lim
    apply no
    rcases (show i.log2=3 ∨ i.log2=4 ∨ 5 ≤ i.log2 by omega) with eq|eq|large
    · exact Or.inl (first_strip tr base lim eq)
    · exact Or.inr (Or.inl (second_strip tr base lim eq))
    exact Or.inr (Or.inr ⟨_,large,win.limit,later_strip win large⟩)
  exact loss ⟨by simpa [row] using both 0 (by decide),by simpa [row,add_comm] using both 1 (by decide)⟩

end Stripes.Left

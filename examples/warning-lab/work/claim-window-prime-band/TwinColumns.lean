import ReadBoth

namespace Window.PrimeBand
open Window.Turn

-- At the first address the count stays still for one digit. Its
-- companion moves. At the second address the count itself moves.
theorem cross17 :
    Same 17 1 9 ∧ Still count16 17 1 ∧
    Responsive fit16 17 1 ∧ Responsive count16 17 9 := by
  refine ⟨by decide +kernel,?_,⟨12,?_⟩,⟨8,?_⟩⟩
  · unfold Still;decide +kernel
  · decide +kernel
  · decide +kernel

def Twin (d x y : ℕ) : Prop :=
  x%17=1 ∧ y%17=9 ∧ Same (17^d) x y

variable {x y u v d : ℕ}

theorem at_one (h : x%17=1) : 1 ≡ x [MOD 17] :=
  (show x ≡ 1 [MOD 17] from h).symm

theorem at_nine (h : y%17=9) : 9 ≡ y [MOD 17] :=
  (show y ≡ 9 [MOD 17] from h).symm

theorem first_twin : Twin 1 1 9 := ⟨rfl,rfl,cross17.1⟩

theorem advance_twin (deep : 0<d) (hit : Twin d x y) :
    ∃ i < 17, ∃ j < 17, Twin (d+1) (x+17^d*i) (y+17^d*j) := by
  obtain ⟨ox,oy,g⟩ := hit
  have dv := dvd_pow_self 17 deep.ne'
  have a := cross17.2.1.move (at_one ox)
  have b := cross17.2.2.1.move (at_one ox)
  have c := cross17.2.2.2.move (at_nine oy)
  obtain ⟨j,small,cj⟩ := c.choose (by decide) dv g.1.symm
  have ny : y+17^d*j ≡ y [MOD 17^d] := Nat.add_mul_mod_self_left _ _ _
  have ly := ny.of_dvd dv
  obtain ⟨i,low,bi⟩ := b.choose (by decide) dv (g.2.trans (row_agrees _ ny.symm))
  have nx : x+17^d*i ≡ x [MOD 17^d] := Nat.add_mul_mod_self_left _ _ _
  have lx := nx.of_dvd dv
  refine ⟨i,low,j,small,?_,?_,?_⟩
  · exact lx.trans (at_one ox).symm
  · exact ly.trans (at_nine oy).symm
  · rw [Same,pow_succ,Nat.cast_mul]
    exact ⟨(a.constant dv nx.symm).symm.trans cj.symm,bi⟩

theorem Twin.lower (t : Twin (d+1) x y) : Twin d x y :=
  ⟨t.1,t.2.1,t.2.2.lower (Nat.pow_dvd_pow 17 (Nat.le_succ d))⟩

theorem twin_unique (f : Twin d x y) (g : Twin d u v) :
    x ≡ u [MOD 17^d] ∧ y ≡ v [MOD 17^d] := by
  induction d with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ d ih =>
    have left := (at_one f.1).symm.trans (at_one g.1)
    have right := (at_nine f.2.1).symm.trans (at_nine g.2.1)
    by_cases bottom : d=0
    · simpa only [bottom,zero_add,pow_one] using And.intro left right
    have small := (ih f.lower g.lower).1
    have a := cross17.2.1.move (at_one f.1)
    have c := cross17.2.2.2.move (at_nine f.2.1)
    have still : atRow count16 x ≡ atRow count16 u [ZMOD ((17^(d+1):ℕ):ℤ)] := by
      rw [pow_succ,Nat.cast_mul]
      exact a.constant (dvd_pow_self 17 bottom) small
    have uniq := c.separates right (f.2.2.1.symm.trans (still.trans g.2.2.1))
    exact ⟨within checks17.1 (by decide) left ((f.2.2.join (automatic uniq)).join g.2.2.symm),
      uniq⟩

theorem one_twin (deep : 0<d) :
    ∃ x<17^d, ∃ y<17^d, Twin d x y := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases z : d=0
    · subst d;exact ⟨1,by decide,9,by decide,first_twin⟩
    obtain ⟨x,s,y,t,ok⟩ := ih (by omega)
    obtain ⟨i,hi,j,hj,g⟩ := advance_twin (by omega) ok
    have r := Nat.mul_le_mul_left (17^d) (show i≤16 by omega)
    have v := Nat.mul_le_mul_left (17^d) (show j≤16 by omega)
    exact ⟨_,by rw [pow_succ];omega,_,by rw [pow_succ];omega,g⟩

theorem twin_identity (deep : 0<d) (f : Twin d x y) (u v : ℕ) :
    Same (17^d) u v ↔ u ≡ v [MOD 17^d] ∨
      (u ≡ x [MOD 17^d] ∧ v ≡ y [MOD 17^d]) ∨
      (u ≡ y [MOD 17^d] ∧ v ≡ x [MOD 17^d]) := by
  constructor
  · intro h
    have a := h.lower (dvd_pow_self 17 deep.ne')
    rcases lt_trichotomy (u%17) (v%17) with l|e|g
    · have s := listed (by decide) l a
      rw [checks17.2,List.mem_singleton,Prod.mk.injEq] at s
      exact Or.inr (Or.inl (twin_unique ⟨s.1,s.2,h⟩ f))
    · exact Or.inl (within checks17.1 (by decide) e h)
    · have s := listed (by decide) g a.symm
      rw [checks17.2,List.mem_singleton,Prod.mk.injEq] at s
      exact Or.inr (Or.inr (twin_unique ⟨s.1,s.2,h.symm⟩ f).symm)
  · rintro (e|⟨l,r⟩|⟨l,r⟩)
    · exact automatic e
    · exact ((automatic l).join f.2.2).join (automatic r.symm)
    · exact ((automatic l).join f.2.2.symm).join (automatic r.symm)

end Window.PrimeBand

import Offset

/-! A and B each omit an even number a and an odd number b+1.
In either case a and b differ modulo q. The deletion in a competing
design must contain representatives of both gaps. -/
namespace LostDigits
open Finset Seven BinarySlices.Ticket

theorem avoid {m q x y : ℕ} {i j : Model} (hm : 2 ≤ m)
    (ok : Function.Injective (counts q m)) (ne : i ≠ j)
    (hole : x ∈ holes m i) (r : y ≡ x [MOD q]) : y ∉ holes m j := by
  intro h
  apply ne
  apply ok
  rw [counts_iff hm]
  simp only [holes,mem_insert,mem_singleton] at hole h
  rcases hole with rfl|rfl <;> rcases h with rfl|rfl
  · exact Or.inl r.symm
  · exact Or.inr r.symm
  · exact Or.inr (crossed hm j i q r).symm
  have b : left m i ≡ left m j [MOD q] := by
    apply r.symm.add_left_cancel
    rw [add_comm (right m i),add_comm (right m j),
      (bounds hm i).2.2.2.2,(bounds hm j).2.2.2.2]
  exact Or.inl b

structure Outer (q t m : ℕ) (i : Model) (a b : ℕ) : Prop where
  holes_eq : holes m i = {a,b+1}
  ta : t ∣ a
  tb : t ∣ b
  sum : a+b = 2*(2*m)
  diff : ¬ a ≡ b [MOD q]

theorem traces {m d q t a b : ℕ} {r s : Finset ℕ} {i j : Model}
    (hm : 2 ≤ m) (ok : Function.Injective (counts q m))
    (p : 2 ≤ t) (tq : t ∣ q) (low : d+2 < 2*t) (ne : i ≠ j)
    (g : Outer q t m i a b) (hr : stretch d (row m i) r)
    (hs : stretch d (row m j) s) (same : hist q r = hist q s) :
    step t q a b ∧ ∃ x y : ℕ,
      x ∈ full m \ s ∧ y+1 ∈ full m \ s ∧ x ∉ holes m j ∧ y+1 ∉ holes m j ∧
      x ≡ a [MOD q] ∧ y ≡ b [MOD q] ∧ (x+t=y ∨ y+t=x) ∧ 3 ≤ t := by
  have ha : a ∈ holes m i := by rw [g.holes_eq]; simp
  have hb : b+1 ∈ holes m i := by rw [g.holes_eq]; simp
  obtain ⟨x,hx,ax⟩ := from_gap hm hr.1.1 hs.1.1 same ha
  obtain ⟨z,hz,bz⟩ := from_gap hm hr.1.1 hs.1.1 same hb
  have nx := avoid hm ok ne ha ax
  have nz := avoid hm ok ne hb bz
  have xt := (ax.of_dvd tq).trans (Nat.modEq_zero_iff_dvd.mpr g.ta)
  have zt : z ≡ 1 [MOD t] :=
    (bz.of_dvd tq).trans ((Nat.modEq_zero_iff_dvd.mpr g.tb).add_right 1)
  have nz0 : z ≠ 0 := by
    intro eq
    exact (by decide : 0 ≠ 1) ((eq ▸ zt : 0 ≡ 1 [MOD t]).eq_of_lt_of_lt (by omega) (by omega))
  have neq : x ≠ z := by
    rintro rfl
    exact (by decide : 0 ≠ 1) ((xt.symm.trans zt).eq_of_lt_of_lt (by omega) (by omega))
  have dd := two_needed hs hx hz nx nz neq
  have l := width hm hs hx hz nx nz
  have u := width hm hs hz hx nz nx
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz0
  have by' : y ≡ b [MOD q] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) bz
  have w : x < y+2*t := by omega
  have v : y < x+2*t := by omega
  have jump := (short tq g.ta g.tb ax by' w v).resolve_left g.diff
  refine ⟨jump,x,y,hx,hz,nx,nz,ax,by',?_,by omega⟩
  have tx := Nat.modEq_zero_iff_dvd.mp xt
  have ty := Nat.modEq_zero_iff_dvd.mp ((by'.of_dvd tq).trans (Nat.modEq_zero_iff_dvd.mpr g.tb))
  rcases lt_trichotomy x y with less|e|less
  · exact Or.inl (near less v tx ty).symm
  · exact False.elim (g.diff (ax.symm.trans (e ▸ by' : x ≡ b [MOD q])))
  exact Or.inr (near less w ty tx).symm

theorem away {m d q t a b : ℕ} {r s : Finset ℕ} {i : Model}
    (hm : 2 ≤ m) (ok : Function.Injective (counts q m))
    (p : 2 ≤ t) (tq : t ∣ q) (tm : t ∣ m) (big : 5*t ≤ q)
    (low : d+2 < 2*t) (ne : i ≠ 2)
    (g : Outer q t m i a b) (hr : stretch d (row m i) r)
    (hs : stretch d (row m 2) s) (same : hist q r = hist q s) : False := by
  obtain ⟨jump,x,y,hx,hy,nx,ny,ax,yb,diff,size⟩ := traces hm ok p tq low ne g hr hs same
  have hc : 2*m ∈ holes m 2 := by simp [holes,left]
  obtain ⟨c,gc,cc⟩ := from_gap hm hs.1.1 hr.1.1 same.symm hc
  have nc := avoid hm ok ne.symm hc cc
  have beside : ∃ z ∈ full m \ s, (z+1=x ∨ x+1=z) ∧
      ¬ z ≡ x [MOD q] ∧ ¬ z ≡ y+1 [MOD q] := by
    rcases diff with h|h
    · refine ⟨x+1,in_stretch hs hx hy nx ny _ (by omega) (by omega),Or.inr rfl,?_,?_⟩
      · intro eq; have := eq.le_of_lt_add (by omega); omega
      · intro eq; have := eq.add_le_of_lt (by omega); omega
    refine ⟨x-1,in_stretch hs hy hx ny nx _ (by omega) (by omega),Or.inl (by omega),?_,?_⟩
    · intro eq; have := eq.add_le_of_lt (by omega); omega
    · intro eq; have := eq.le_of_lt_add (by omega); omega
  obtain ⟨z,hz,one,zx,zy⟩ := beside
  obtain ⟨w,hw,wz⟩ := transfer (hs.1.1.trans sdiff_subset)
    (hr.1.1.trans sdiff_subset) same.symm hz
  have nw : w ∉ holes m i := by
    rw [g.holes_eq,mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact zx (wz.symm.trans ax.symm)
    exact zy (wz.symm.trans (yb.symm.add_right 1))
  have l := width hm hr gc hw nc nw
  have u := width hm hr hw gc nw nc
  apply off_center (by omega : 0 < t) big g.sum jump
  rcases one with h|h
  · apply short tq g.ta (dvd_mul_of_dvd_right tm 2) _ cc
      (x:=w+1) (by omega) (by omega)
    exact (wz.add_right 1).trans (h ▸ ax : z+1 ≡ a [MOD q])
  have wpos : w ≠ 0 := by
    intro e
    have xt := (ax.of_dvd tq).trans (Nat.modEq_zero_iff_dvd.mpr g.ta)
    have one' : z ≡ 1 [MOD t] := h ▸ xt.add_right 1
    have fail := (wz.of_dvd tq).trans one'
    exact (by decide : 0 ≠ 1) ((e ▸ fail : 0 ≡ 1 [MOD t]).eq_of_lt_of_lt (by omega) (by omega))
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero wpos
  have vx : v ≡ x [MOD q] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (h ▸ wz : v+1 ≡ x+1 [MOD q])
  exact short tq g.ta (dvd_mul_of_dvd_right tm 2) (vx.trans ax) cc (by omega) (by omega)
end LostDigits

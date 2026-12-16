import Threshold

/-! At every positive multiple of six visits, reducing modulo 7 keeps
enough information through three consecutive deletions. -/
namespace LostDigits
open Finset Seven BinarySlices.Ticket

theorem b_holes (m : ℕ) : holes m 1 = {m,3*m+1} := by
  have e : right m 1 = 3*m+1 := by norm_num [right,left]; omega
  simp [holes,e,left]

theorem c_holes (m : ℕ) : holes m 2 = {2*m,2*m+1} := by
  have e : right m 2 = 2*m+1 := by norm_num [right,left]; omega
  simp [holes,e,left]

theorem double_one {m d : ℕ} {j : Model} {r s : Finset ℕ} (hm : 16 ≤ m) (h : m%7 = 2)
    (he : d ≤ 3) (ne : j ≠ 0) (hr : stretch d (row m 0) r) (hs : stretch d (row m j) s)
    (same : hist 7 r = hist 7 s) : False := by
  have gap (z : ℕ) (hz : z%7 = 1) : z ∉ holes m j := by
    fin_cases j
    · exact (ne rfl).elim
    · change z ∉ holes m 1
      rw [b_holes,mem_insert,mem_singleton]; omega
    change z ∉ holes m 2
    rw [c_holes,mem_insert,mem_singleton]; omega
  have A : holes m 0 = {1,4*m} := by simp [holes,left,right]
  obtain ⟨x,hx,x1⟩ := from_gap (x:=1) (by omega) hr.1.1 hs.1.1 same (by rw [A]; simp)
  have ex : x%7 = 1 := x1
  have miss : 1 ∉ r := fun t => (mem_sdiff.mp (hr.1.1 t)).2 (by rw [A]; simp)
  have even : hist 7 (insert 1 r) = hist 7 (insert x s) := by
    funext y
    have e := congrFun same y
    unfold hist at *
    rw [sum_insert miss,sum_insert (mem_sdiff.mp hx).2,ex,e]
  have a : insert 1 r ⊆ full m :=
    insert_subset (mem_range.mpr (by omega)) (hr.1.1.trans sdiff_subset)
  have b : insert x s ⊆ full m :=
    insert_subset (mem_sdiff.mp hx).1 (hs.1.1.trans sdiff_subset)
  have other : 4*m ∈ full m \ insert 1 r := by
    have t : 4*m ∉ r := fun z => (mem_sdiff.mp (hr.1.1 z)).2 (by rw [A]; simp)
    simp only [full,mem_sdiff,mem_range,mem_insert]
    exact ⟨by omega,fun z => t (z.resolve_left (by omega))⟩
  obtain ⟨y,hy,ey⟩ := transfer a b even other
  have yy : y%7 = 1 := by unfold Nat.ModEq at ey; omega
  have n := mem_sdiff.mp hy
  rw [mem_insert,not_or] at n
  have hy' : y ∈ full m \ s := mem_sdiff.mpr ⟨n.1,n.2.2⟩
  have lo := width (by omega : 2 ≤ m) hs hx hy' (gap x ex) (gap y yy)
  have hi := width (by omega : 2 ≤ m) hs hy' hx (gap y yy) (gap x ex)
  omega

theorem b_span {m d a b : ℕ} {s : Finset ℕ} (hm : 16 ≤ m)
    (he : d ≤ 3) (hs : stretch d (row m 1) s) (ha : a ∈ full m \ s) (hb : b ∈ full m \ s)
    (xa : a ∉ holes m 1) (xb : b ∉ holes m 1) : b ≤ a+3 := by
  have w := width (by omega : 2 ≤ m) hs ha hb xa xb
  let skip := if a ≤ m then m else 3*m+1
  have sub : Icc a b ⊆ (row m 1 \ s) ∪ {skip} := by
    intro x h
    obtain ⟨l,u⟩ := mem_Icc.mp h
    have t := in_stretch hs ha hb xa xb x l u
    by_cases g : x ∈ holes m 1
    · apply mem_union_right
      rw [b_holes,mem_insert,mem_singleton] at g
      rw [mem_singleton]
      unfold skip
      split <;> omega
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp t).1,g⟩,(mem_sdiff.mp t).2⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc,card_singleton] at bound
  have := hs.1.2
  omega

theorem middle_pair {m d : ℕ} {r s : Finset ℕ} (hm : 16 ≤ m) (h : m%7 = 2)
    (he : d ≤ 3) (hr : stretch d (row m 1) r) (hs : stretch d (row m 2) s)
    (same : hist 7 r = hist 7 s) : False := by
  have lo : 2 ≤ m := by omega
  obtain ⟨x,hx,a⟩ := from_gap (x:=3*m+1) lo hr.1.1 hs.1.1 same (by rw [b_holes]; simp)
  obtain ⟨y,hy,b⟩ := from_gap (x:=m) lo hr.1.1 hs.1.1 same (by rw [b_holes]; simp)
  unfold Nat.ModEq at a b
  have nx : x ∉ holes m 2 := by rw [c_holes,mem_insert,mem_singleton]; omega
  have ny : y ∉ holes m 2 := by rw [c_holes,mem_insert,mem_singleton]; omega
  have l := width lo hs hx hy nx ny
  have u := width lo hs hy hx ny nx
  have eq : y = x+2 := by omega
  have between := in_stretch hs hx hy nx ny (x+1) (by omega) (by omega)
  obtain ⟨z,hz,z1⟩ := transfer (hs.1.1.trans sdiff_subset)
    (hr.1.1.trans sdiff_subset) same.symm between
  obtain ⟨v,hv,v4⟩ := from_gap (x:=2*m) lo hs.1.1 hr.1.1 same.symm (by rw [c_holes]; simp)
  obtain ⟨w,hw,w5⟩ := from_gap (x:=2*m+1) lo hs.1.1 hr.1.1 same.symm (by rw [c_holes]; simp)
  unfold Nat.ModEq at z1 v4 w5
  have nz : z ∉ holes m 1 := by rw [b_holes,mem_insert,mem_singleton]; omega
  have nv : v ∉ holes m 1 := by rw [b_holes,mem_insert,mem_singleton]; omega
  have nw : w ∉ holes m 1 := by rw [b_holes,mem_insert,mem_singleton]; omega
  have s1 := b_span hm he hr hz hv nz nv
  have s2 := b_span hm he hr hv hz nv nz
  have s3 := b_span hm he hr hz hw nz nw
  have s4 := b_span hm he hr hw hz nw nz
  have s5 := b_span hm he hr hw hv nw nv
  have s6 := b_span hm he hr hv hw nv nw
  omega

theorem seven_safe (n d : ℕ) (he : d ≤ 3) : reads 7 (6*n+4) d := by
  have hm : 16 ≤ 2^(6*n+4) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 6*n+4 by omega)
  have h : 2^(6*n+4)%7 = 2 := by have := BinarySlices.periodic n; omega
  apply (reads_iff ..).mpr
  intro i j r s _ hr hs same
  fin_cases i <;> fin_cases j <;> try rfl
  · exact (double_one hm h he (by decide) hr hs same).elim
  · exact (double_one hm h he (by decide) hr hs same).elim
  · exact (double_one hm h he (by decide) hs hr same.symm).elim
  · exact (middle_pair hm h he hr hs same).elim
  · exact (double_one hm h he (by decide) hs hr same.symm).elim
  exact (middle_pair hm h he hs hr same.symm).elim
end LostDigits

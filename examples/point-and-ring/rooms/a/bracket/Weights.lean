import Planes

/-! Four rational certificates cover all integral pairs (m,n).
No search limit on sensor count is used. -/
noncomputable section
namespace RingLab.Probe.Band

def r00 : Rate := ⟨⟨29000,2831.739203⟩,⟨3037,629.145530⟩,3026.140924⟩
def r01 : Rate := ⟨⟨29019,2832.975919⟩,⟨2886,608.114659⟩,3017.822929⟩
def r10 : Rate := ⟨⟨27442,2729.386849⟩,⟨3105,638.502091⟩,2931.570197⟩
def r11 : Rate := ⟨⟨27461,2730.646533⟩,⟨2949,616.932670⟩,2922.798448⟩

set_option maxHeartbeats 1100000
theorem safe : Good r00 ∧ Good r01 ∧ Good r10 ∧ Good r11 := by
  norm_num [Good,Well,Valid,Floor,Ceiling,Rate.shared,Rate.more,
    cutLow,cutHigh,sideLow,room,r00,r01,r10,r11]

theorem selection (m n : ℕ) :
    ∃ r : Rate, Good r ∧ 62433.7 < r.base m n ∧
    (r.base m n < 62435.3 → (m=29 ∨ m=30) ∧ (n=28 ∨ n=29)) := by
  obtain ⟨s0,s1,s2,s3⟩ := safe
  have near (r : Rate) (i j : ℕ)
      (bound : 62433.7<r.base i j)
      (l : (m:ℝ)*r.marginalB ≥ i*r.marginalB + (if m=i then 0 else 2))
      (u : (n:ℝ)*r.marginalC ≥ j*r.marginalC + (if n=j then 0 else 2)) :
      62433.7<r.base m n ∧ (r.base m n<62435.3 → m=i ∧ n=j) := by
    unfold Rate.base at bound ⊢
    split_ifs at l u <;> constructor <;> first | linarith | intro h;constructor <;> first | assumption | linarith
  have down (x : ℝ) (hx : x ≤ -2) {a b : ℕ} (le : a≤b) :
      (a:ℝ)*x ≥ b*x+(if a=b then 0 else 2) := by
    split
    · subst a;simp
    have c : (a:ℝ)+1≤b := by exact_mod_cast (by omega : a+1≤b)
    nlinarith
  have up (x : ℝ) (hx : 2≤x) {a b : ℕ} (le : b≤a) :
      (a:ℝ)*x ≥ b*x+(if a=b then 0 else 2) := by
    split
    · subst a;simp
    have c : (b:ℝ)+1≤a := by exact_mod_cast (by omega : b+1≤a)
    nlinarith
  rcases le_or_gt m 29 with low|high <;> rcases le_or_gt n 28 with left|right
  · have h := near r00 29 28 (by norm_num [Rate.base,Rate.marginalB,Rate.marginalC,
        Rate.more,r00,ceilingB,ceilingC])
      (down _ (by norm_num [Rate.marginalB,ceilingB,r00]) low)
      (down _ (by norm_num [Rate.marginalC,Rate.more,ceilingC,r00]) left)
    exact ⟨_,s0,h.1,fun t ↦ ⟨.inl (h.2 t).1,.inl (h.2 t).2⟩⟩
  · have h := near r01 29 29 (by norm_num [Rate.base,Rate.marginalB,Rate.marginalC,
        Rate.more,r01,ceilingB,ceilingC])
      (down _ (by norm_num [Rate.marginalB,ceilingB,r01]) low)
      (up _ (by norm_num [Rate.marginalC,Rate.more,ceilingC,r01]) right)
    exact ⟨_,s1,h.1,fun t ↦ ⟨.inl (h.2 t).1,.inr (h.2 t).2⟩⟩
  · have h := near r10 30 28 (by norm_num [Rate.base,Rate.marginalB,Rate.marginalC,
        Rate.more,r10,ceilingB,ceilingC])
      (up _ (by norm_num [Rate.marginalB,ceilingB,r10]) high)
      (down _ (by norm_num [Rate.marginalC,Rate.more,ceilingC,r10]) left)
    exact ⟨_,s2,h.1,fun t ↦ ⟨.inr (h.2 t).1,.inl (h.2 t).2⟩⟩
  · have h := near r11 30 29 (by norm_num [Rate.base,Rate.marginalB,Rate.marginalC,
        Rate.more,r11,ceilingB,ceilingC])
      (up _ (by norm_num [Rate.marginalB,ceilingB,r11]) high)
      (up _ (by norm_num [Rate.marginalC,Rate.more,ceilingC,r11]) right)
    exact ⟨_,s3,h.1,fun t ↦ ⟨.inr (h.2 t).1,.inr (h.2 t).2⟩⟩

theorem at29 : 62435.202<r01.base 29 29 := by
  norm_num [Rate.base,Rate.marginalB,Rate.marginalC,Rate.more,r01,ceilingB,ceilingC]

#print axioms safe
#print axioms selection
#print axioms at29
end RingLab.Probe.Band

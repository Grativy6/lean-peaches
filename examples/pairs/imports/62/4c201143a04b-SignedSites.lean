import CutPairs

namespace SignedSites
open SevenDesk SevenDesk.Site CutPairs

def good (a b c d : ℤ) :=
  a≠0 ∧ b≠0 ∧ c≠0 ∧ d≠0 ∧ a+b≠0 ∧
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d
def tags (a b c d : ℤ) := vec (a*b) (a*c) (a*d) (b*c) (b*d) (c*d) 0

variable {a b c d : ℤ}

lemma different {g : Row} (h : apart g) (i j : Site) (ne : i≠j) : g i≠g j :=
  fun eq => ne (h _ _ eq)

theorem needed (bal : a+b=c+d) (h : apart (tags a b c d)) : good a b c d := by
  have f : a*b≠0 := different h ab p (by decide)
  have g : c*d≠0 := different h cd p (by decide)
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp f
  obtain ⟨hc,hd⟩ := mul_ne_zero_iff.mp g
  refine ⟨ha,hb,hc,hd,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    apply different h ac bd (by decide)
    change a*c=b*d
    rw [show b= -a by omega,show d= -c by omega]
    ring
  · exact fun e => different h ac bc (by decide) (congrArg (·*c) e)
  · exact fun e => different h ad cd (by decide) (congrArg (·*d) e)
  · exact fun e => different h ac cd (by decide)
      (show a*c=c*d by rw [e,mul_comm])
  · exact fun e => different h ab ac (by decide) (congrArg (a*·) e)
  · exact fun e => different h ab ad (by decide) (congrArg (a*·) e)
  · exact fun e => different h ac ad (by decide) (congrArg (a*·) e)

lemma cross (bal : a+b=c+d) (safe : good a b c d) :
    a*b≠c*d ∧ a*c≠b*d ∧ a*d≠b*c := by
  obtain ⟨_,_,_,_,sum,_,u,v,_⟩ := safe
  have e : b=c+d-a := by omega
  refine ⟨?_,?_,?_⟩
  · intro h
    apply mul_ne_zero (sub_ne_zero.mpr u) (sub_ne_zero.mpr v)
    calc
      _ = c*d-a*b := by rw [e];ring
      _ = 0 := by rw [h,sub_self]
  · intro h
    apply mul_ne_zero (sub_ne_zero.mpr v) sum
    calc
      _ = a*c-b*d := by rw [e];ring
      _ = 0 := by rw [h,sub_self]
  · intro h
    apply mul_ne_zero (sub_ne_zero.mpr u) sum
    calc
      _ = a*d-b*c := by rw [e];ring
      _ = 0 := by rw [h,sub_self]

theorem enough (bal : a+b=c+d) (safe : good a b c d) : apart (tags a b c d) := by
  obtain ⟨r,s,t⟩ := cross bal safe
  obtain ⟨ha,hb,hc,hd,_,e,f,g,h,i,j⟩ := safe
  have l : a*b≠b*c := by rw [mul_comm a]; exact fun u => f (mul_left_cancel₀ hb u)
  have m : a*b≠b*d := by rw [mul_comm a]; exact fun u => g (mul_left_cancel₀ hb u)
  have n : a*c≠c*d := by rw [mul_comm a]; exact fun u => g (mul_left_cancel₀ hc u)
  have o : b*c≠c*d := by rw [mul_comm b]; exact fun u => i (mul_left_cancel₀ hc u)
  intro x y eq
  cases x <;> cases y <;> first
    | rfl
    | simp [tags,vec,mul_eq_mul_left_iff,mul_eq_mul_right_iff,ha,hb,hc,hd,
        e,f,h,i,j,r,s,t,l,m,n,o,eq_comm] at eq

theorem rule (bal : a+b+c+d=0) : protects (mark a b c d) ↔ good a b (-c) (-d) := by
  have eq : mark a b c d=tags a b (-c) (-d) := by simp [mark,tags]
  have h : a+b= -c + -d := by omega
  rw [eq,exactly]
  exact ⟨needed h,enough h⟩

def mass (a b c d : ℤ) := a.natAbs+b.natAbs+c.natAbs+d.natAbs

theorem lower (bal : a+b+c+d=0) (ok : protects (mark a b c d)) :
    8≤mass a b c d := by
  have h := (rule bal).mp ok
  unfold good at h
  unfold mass
  omega

theorem new_plan : protects (mark 1 (-2) (-2) 3) ∧ mass 1 (-2) (-2) 3=8 := by
  rw [rule (by decide)]
  unfold good mass
  decide

end SignedSites

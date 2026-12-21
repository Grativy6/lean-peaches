import Pulse

/- At a nonquiet p, prescribe the four masses in time order
   HH, HC, CH, CC as 1, x, y, 3-x-y. The separate quiet case
   remains quiet. Two successive signed transfers realize the plan. -/
noncomputable section
namespace TwoForks
open GapWord Pattern Flow Masks Finset FreePlan Pulse
variable {N : ℕ} {x y : Word → ℕ}

def one (x : Word → ℕ) (p : Word) : ℝ := (1-x p)/2

def two (x y : Word → ℕ) : Word → ℝ
  | [] => 0
  | false::p => -one x p
  | true::p => 1-y p+one x p

def factor (N : ℕ) (x y : Word → ℕ) (u : Word) :=
  1+wave N (one x) u+wave (N+1) (two x y) u

theorem balance (S : Finset Word) (v : Word → ℕ) (s : (∑ p∈S,v p)=S.card) :
    (∑ p∈S, (1-(v p:ℝ)))=0 := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum,s,sub_self]

theorem sum_one (S : Finset Word) (v : Word → ℕ) (s : (∑ p∈S,v p)=S.card) :
    (∑ p∈S, one v p)=0 := by
  simp only [one,div_eq_mul_inv]
  rw [← sum_mul,balance S v s,zero_mul]

theorem first (g : Game N x y) : Pulse.zero N (one x) := by
  intro p l
  rw [Bundle.group,l]
  exact sum_one _ _ (g.left _ _).1

theorem second (g : Game N x y) : Pulse.zero (N+1) (two x y) := by
  rintro (_|⟨d,p⟩) l
  · simp at l
  simp only [List.length_cons,Nat.succ.injEq] at l
  rw [Bundle.group,List.length_cons,l]
  cases d
  · rw [GapWord.last,changes,holding N _ _ ((in_range p).trans_eq l),
      sum_image (injective false).injOn]
    simp only [two,sum_neg_distrib,sum_one _ _ (g.left _ _).1,neg_zero]
  rw [GapWord.last,changes,l,moving,sum_image (injective true).injOn]
  simp only [two,sum_add_distrib,balance _ _ (g.right _).sum,
    sum_one _ _ (Spaces.left_sum g.left _),add_zero]

theorem origin (p : Word) (l : p.length≤N) : factor N x y p=1 := by
  rw [factor,Pulse.old p l,Pulse.old p (l.trans (Nat.le_succ _)),add_zero,add_zero]

theorem move (g : Game N x y) (p : Word) (d : Bool) :
    factor N x y (d::p) = factor N x y p + Tilt.sign d *
      ((if p.length=N then one x p else 0) + (if p.length=N+1 then two x y p else 0)) := by
  rw [factor,factor,Pulse.step (first g),Pulse.step (second g)]
  ring

theorem counts (g : Game N x y) (p : Word) (l : p.length=N) :
    factor N x y (false::false::p)=1 ∧ factor N x y (true::false::p)=x p ∧
    factor N x y (false::true::p)=y p ∧
    factor N x y (true::true::p)=(3:ℝ)-x p-y p := by
  simp only [move g,List.length_cons,l,origin p l.le,two,one,Tilt.sign,Bool.false_eq_true,
    ite_false,ite_true,show N+1≠N by omega,show N≠N+1 by omega]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem integer (g : Game N x y) (u : Word) (l : N+2≤u.length) :
    ∃ j : ℕ, factor N x y u=j := by
  induction u with
  | nil => simp at l
  | cons d u ih =>
    rcases eq_or_lt_of_le l with s|s
    · rcases u with _|⟨e,p⟩
      · simp at s
      have len : p.length=N := by simp at s;omega
      obtain ⟨hh,hc,ch,cc⟩ := counts g p len
      cases d <;> cases e
      · exact ⟨1,by simpa using hh⟩
      · exact ⟨_,ch⟩
      · exact ⟨_,hc⟩
      have t := (g.right (changes p)).cap p ((by_count _ _ _).mpr ⟨len,rfl⟩)
      refine ⟨3-(x p+y p),?_⟩
      rw [cc,Nat.cast_sub t,Nat.cast_add,Nat.cast_ofNat]
      ring
    have big : N+2≤u.length := Nat.le_of_lt_succ s
    rw [move g,ite_eq_right (by omega : u.length≠N),ite_eq_right (by omega : u.length≠N+1),
      zero_add,mul_zero,add_zero]
    exact ih big

end TwoForks

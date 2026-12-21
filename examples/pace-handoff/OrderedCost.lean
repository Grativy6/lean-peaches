import OrderedPace

/- Bracket the new value (f+1)/(t+1) by two old readings that
   really can precede it. Neither can share its label. These
   intervals concatenate, forcing two jumps per new value. -/
namespace OrderedCost
open Pace OrderedPace PaceTrial
variable {t m f : ℕ} {F : ℝ → ℕ}

theorem bracket (v : visible t) (a : 0<f) (b : f<t) :
    ∃ r, armed t r f ∧ rate t f<rate (t+1) (f+1) ∧
      rate (t+1) (f+1)<rate r f ∧ rate r f≤rate t (f+1) := by
  let d := (t+1)/(f+1)
  have lt : d*(f+1)<t+1 := by
    have u := Nat.div_mul_le_self (t+1) (f+1)
    apply lt_of_le_of_ne u
    intro e
    obtain ⟨r,c,z⟩ := PaceMeaning.witness a b (Dvd.intro_left _ e)
    exact v _ _ c z
  have hi : t+1<(f+1)*(d+1) := Nat.lt_mul_div_succ (t+1) (by omega)
  have le : d≤t := by
    have := Nat.le_mul_of_pos_right d (show 0<f+1 by omega)
    omega
  let r := t-d
  have s : r+d=t := Nat.sub_add_cancel le
  have j : r*(f+1)+d*(f+1)=t*(f+1) := by rw [← Nat.add_mul,s]
  have u : f*t≤(f+1)*r := by nlinarith
  have y : (f+1)*r<f*(t+1) := by nlinarith
  have q : f≤r := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<f+1)
    exact (Nat.mul_comm (f+1) f).le.trans ((Nat.mul_le_mul_left f b).trans u)
  have r0 : 0<r := a.trans_le q
  have t0 : 0<t := by omega
  refine ⟨r,⟨a,q,Nat.sub_le t d,b⟩,?_,?_,?_⟩
  · rw [rate,rate,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show f*(t+1)<(f+1)*t by nlinarith)
  · rw [rate,rate,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast y
  rw [rate,rate,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast u

theorem two_steps (v : visible t) (h : Monotone F) (g : separate t F)
    (a : 0<f) (b : f<t) : F (rate t f)+2≤F (rate t (f+1)) := by
  obtain ⟨r,e,x,y,z⟩ := bracket v a b
  have l := lt_of_le_of_ne (h x.le) (g t f ⟨a,b.le,le_rfl,b⟩)
  have m := lt_of_le_of_ne (h y.le) (Ne.symm (g r f e))
  have n := h z
  omega

theorem counts (v : visible t) (h : Monotone F) (g : separate t F)
    (z : f+1≤t) : 2*f ≤ F (rate t (f+1)) := by
  induction f with
  | zero => exact Nat.zero_le _
  | succ f ih =>
    have a := two_steps v h g (Nat.succ_pos f) z
    rw [Nat.mul_succ]
    exact (Nat.add_le_add_right (ih (by omega)) 2).trans a

theorem iff_fit (l : 2≤t) : fits t m ↔ visible t ∧ 2*(t-1)+1≤m := by
  constructor
  · rintro ⟨T,h,g,p⟩
    have v : visible t := fun r f a e => p r f a (congrArg T ((equal a).mpr e))
    have z := counts v h p (by omega : t-1+1≤t)
    exact ⟨v,(z.trans_lt (g _))⟩
  rintro ⟨v,k⟩
  exact ⟨code t,ordered t,fun x => (range_bound t x).trans_le k,reads v⟩

theorem thirty_five : fits 18 m ↔ 35≤m := by
  rw [iff_fit (by decide)]
  exact ⟨And.right,fun g => ⟨nineteen,g⟩⟩

end OrderedCost

import SevenBranch

/- A single binary expansion, read with either sign, determines the
   sample-seven test. All congruences here are ordinary integer ones. -/
namespace Stripes.Seven
open Center

variable {m e u d : ℕ} {x y : ℤ}

def Lift (x : ℤ) (d : ℕ) : Prop := ¬2 ∣ x ∧ (2:ℤ)^d ∣ 449*x^2+15

def Word (m e u : ℕ) (x : ℤ) : Prop :=
  ∃ h : ℤ, x=u+(unitWidth m:ℤ)*h ∧ (2:ℤ)^(e+1) ∣ 201601*h-339113

theorem cancel_odd (odd : ¬2 ∣ x) : (2:ℤ)^d ∣ x*y ↔ (2:ℤ)^d ∣ y := by
  constructor
  · intro h
    exact (OrderTwo.unit odd).cancel_lower (by simpa using h)
  · exact fun h => dvd_mul_of_dvd_right h _

theorem next_lift (large : 3 ≤ d) (root : Lift x d) :
    Lift x (d+1) ∨ Lift (x+2^(d-1)) (d+1) := by
  obtain ⟨odd,q,eq⟩ := root
  by_cases div : 2 ∣ q
  · exact Or.inl ⟨odd,by rw [eq,pow_succ]; exact mul_dvd_mul (dvd_refl _) div⟩
  have more : (2:ℤ) ∣ 2^(d-1) := by
    simpa using pow_dvd_pow (2:ℤ) (by omega : 1 ≤ d-1)
  have even : (2:ℤ) ∣ 2^(d-2) := by
    simpa using pow_dvd_pow (2:ℤ) (by omega : 1 ≤ d-2)
  refine Or.inr ⟨by omega,?_⟩
  have step : (2:ℤ)^d=2*2^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have prev : (2:ℤ)^(d-1)=2*2^(d-2) := by rw [← pow_succ',show d-2+1=d-1 by omega]
  have claim : 449*(x+2^(d-1))^2+15=2^d*(q+449*x+449*2^(d-2)) := by
    rw [step,prev] at eq ⊢
    linear_combination eq
  rw [claim,pow_succ]
  exact mul_dvd_mul (dvd_refl _) (by omega)

theorem has_lift (d : ℕ) : ∃ x : ℤ, Lift x d := by
  by_cases early : d ≤ 3
  · exact ⟨1,by decide,dvd_trans (pow_dvd_pow _ early) (by decide)⟩
  have go (n : ℕ) (hn : 3 ≤ n) : ∃ x : ℤ, Lift x n := by
    induction n,hn using Nat.le_induction with
    | base => exact ⟨1,by decide,by decide⟩
    | succ n lo ih =>
      obtain ⟨x,hx⟩ := ih
      exact (next_lift lo hx).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  exact go _ (by omega)

theorem two_signs (one : ¬2 ∣ x) (two : ¬2 ∣ y) :
    (2:ℤ)^(d+1) ∣ x^2-y^2 ↔ (2:ℤ)^d ∣ x-y ∨ (2:ℤ)^d ∣ x+y := by
  have a : (2:ℤ)^1 ∣ x-y := by norm_num;omega
  have b : (2:ℤ)^1 ∣ x+y := by norm_num;omega
  rw [sq_sub_sq,add_comm d,pow_add]
  constructor
  · intro div
    by_cases left : (4:ℤ) ∣ x+y
    · right
      have exact1 : OrderTwo 1 (x-y) := ⟨a,by norm_num;omega⟩
      exact exact1.cancel_lower (by rw [pow_add,mul_comm (x-y)];exact div)
    left
    have exact1 : OrderTwo 1 (x+y) := ⟨b,by norm_num;omega⟩
    exact exact1.cancel_lower (by rwa [pow_add])
  rintro (h|h)
  · exact mul_dvd_mul b h
  · rw [mul_comm (x+y)]
    exact mul_dvd_mul a h

theorem read_sign (late : 28 ≤ m) (e u : ℕ) (x : ℤ) :
    (2:ℤ)^(m+e-1) ∣ (shifted (unitWidth m) u:ℤ)-201601*x ↔ Word m e u x := by
  let L := (unitWidth m:ℤ)
  have pos : L ≠ 0 := by unfold L unitWidth;positivity
  have eq : (2:ℤ)^(m+e-1)=L*2^(e+1) := by
    unfold L unitWidth
    push_cast
    rw [← pow_add,show m-2+(e+1)=m+e-1 by omega]
  rw [eq,shifted]
  push_cast
  change L*2^(e+1) ∣ 201601*(u:ℤ)+339113*L-201601*x ↔ _
  have factor (h : ℤ) (hx : x=u+L*h) :
      201601*(u:ℤ)+339113*L-201601*x= -(L*(201601*h-339113)) := by rw [hx];ring
  constructor
  · intro div
    have part := dvd_trans (dvd_mul_right L (2^(e+1))) div
    have sub : L ∣ 201601*(x-(u:ℤ)) := by
      have h := dvd_sub (dvd_mul_left L 339113) part
      convert h using 1
      ring
    have link : L ∣ x-(u:ℤ) := by
      unfold L unitWidth at sub ⊢
      push_cast at sub ⊢
      exact (cancel_odd (by decide : ¬(2:ℤ) ∣ 201601)).mp sub
    obtain ⟨h,hh⟩ := link
    have hx : x=u+L*h := by omega
    rw [factor h hx,dvd_neg,mul_dvd_mul_iff_left pos] at div
    exact ⟨h,hx,div⟩
  rintro ⟨h,hx,ok⟩
  rw [factor h hx,dvd_neg,mul_dvd_mul_iff_left pos]
  exact ok

theorem binary_test (late : 28 ≤ m) (odd : Odd u) (extra : e+4 ≤ m)
    (root : Lift x (m+e)) :
    High (reading m u e) (↑(2*m+e:ℕ)) ↔ Word m e u x ∨ Word m e u (-x) := by
  let Y := (shifted (unitWidth m) u:ℤ)
  let A := 201601*x
  have mul_odd (b : ℤ) (h : ¬2 ∣ b) : ¬(2:ℤ) ∣ 201601*b := by
    simpa only [pow_one] using mt (cancel_odd (d:=1) (y:=b)
      (by decide : ¬(2:ℤ) ∣ 201601)).mp (by simpa using h : ¬(2:ℤ)^1 ∣ b)
  have alpha : ¬2 ∣ A := mul_odd _ root.1
  have beta : ¬2 ∣ Y := by
    have even : 2 ∣ unitWidth m := by
      unfold unitWidth
      simpa only [pow_one] using pow_dvd_pow 2 (by omega : 1 ≤ m-2)
    unfold Y shifted
    push_cast
    have right : (2:ℤ) ∣ 339113*↑(unitWidth m) :=
      dvd_mul_of_dvd_right (by exact_mod_cast even) _
    rw [dvd_add_left right]
    apply mul_odd
    exact_mod_cast (show ¬2 ∣ u by rw [← even_iff_two_dvd,Nat.not_even_iff_odd];exact odd)
  have div : (2:ℤ)^(m+e) ∣ 449*A^2+15*201601^2 := by
    convert dvd_mul_of_dvd_right root.2 ((201601:ℤ)^2) using 1
    unfold A
    ring
  rw [criterion late odd extra]
  have move : (2:ℤ)^(m+e) ∣ (check (unitWidth m) u:ℤ) ↔ (2:ℤ)^(m+e) ∣ Y^2-A^2 := by
    rw [← cancel_odd (y:=Y^2-A^2) (by decide : ¬(2:ℤ) ∣ 449)]
    have hh : (check (unitWidth m) u:ℤ) = 449*(Y^2-A^2)+(449*A^2+15*201601^2) := by
      unfold check Y
      push_cast
      ring
    rw [hh]
    exact dvd_add_left div
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Nat.cast_ofNat,move,
    show m+e=m+e-1+1 by omega,two_signs beta alpha,← read_sign late,← read_sign late]
  unfold Y A
  rw [mul_neg,sub_neg_eq_add]

end Stripes.Seven

import EndlessRows

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

open Reflection
variable {D' W' : ℕ}

theorem Row.cost_small (row : Row A b β x C D W) (inside : A ≤ b) :
    C=Run.cost b A := by
  have rem := row.same
  have short := row.data.short
  have le := inside.trans rem.symm.le
  have eq := equal_cost le (show x%2^19=b%2^19 by rw [rem,Nat.mod_eq_of_lt short])
  exact row.cost.symm.trans eq

/-- For the 138 family, the odd return always occurs two levels
    later. For the other families, parity of the common cost selects
    which side admits a continuing extension. -/
theorem roles (base : a=138 ∨ a=394 ∨ a=650)
    (even : Row A (start a 0) (rate a 0) x C D W)
    (odd : Row A (start a 1) (rate a 1) y C D' W') :
    if a=138 then D'=D+2 ∧ W=W'+2 ∧
      (2*(D:ℤ)+rate a 0=C ↔ 2*(D':ℤ)+rate a 1=C)
    else if C%2=0 then D'=D+1 ∧ W=W'+1 ∧
      2*(D:ℤ)+rate a 0<C ∧ 2*(D':ℤ)+rate a 1=C
    else D'=D ∧ W'=W ∧ 2*(D:ℤ)+rate a 0=C ∧ 2*(D':ℤ)+rate a 1<C := by
  have ec := even.toChoice.prices
  have oc := odd.toChoice.prices
  rcases base with rfl|rfl|rfl <;> norm_num [rate] at ec oc ⊢ <;> (try split) <;> omega

theorem Prefix.rows (p : Prefix A a n) :
    ∃ C D W D' W' x y,
      Row A (start a 0) (rate a 0) x C D W ∧ Row A (start a 1) (rate a 1) y C D' W' ∧
      D ≤ D' ∧ D+W=D'+W' ∧ Paired A W' x y := by
  have lt := p.info (by decide : 0 < 2)
  have rt := p.info (by decide : 1 < 2)
  exact (p.window (by decide : 0 < 2)).pair (p.window (by decide : 1 < 2))
    (by omega) (by rcases p.base with rfl|rfl|rfl <;> decide)

theorem common (p : Prefix A a n) :
    ∃ C D W D' W' x y,
      Row A (start a 0) (rate a 0) x C D W ∧ Row A (start a 1) (rate a 1) y C D' W' ∧
      Paired A W' x y ∧
      (if a=138 then D'=D+2 ∧ W=W'+2 ∧
        (2*(D:ℤ)+rate a 0=C ↔ 2*(D':ℤ)+rate a 1=C)
       else if C%2=0 then D'=D+1 ∧ W=W'+1 ∧
        2*(D:ℤ)+rate a 0<C ∧ 2*(D':ℤ)+rate a 1=C
       else D'=D ∧ W'=W ∧ 2*(D:ℤ)+rate a 0=C ∧ 2*(D':ℤ)+rate a 1<C) := by
  obtain ⟨_,_,_,_,_,_,_,left,right,_,_,pair⟩ := p.rows
  exact ⟨_,_,_,_,_,_,_,left,right,pair,roles p.base left right⟩

theorem before_cost {s : ℕ} (low : A ≤ b) (small : b < 2^19)
    (test : ((Ico 1 19).filter (fun j => 2^j ≤ A%2^j+(b-A)%2^j)).card=s) :
    Run.cost b A=A+s := by
  rw [Run.cost,borrow_cut (show A ≤ b%2^19 by rwa [Nat.mod_eq_of_lt small]),test]

theorem at394 :
    ∃ x y, Row 394 122318 (-1) x 394 197 199 ∧
      Row 394 402363 (-2) y 394 198 198 ∧ Paired 394 198 x y := by
  obtain ⟨C,D,W,D',W',x,y,u,v,_,_,pair⟩ :=
    (straight (by decide : 394=138 ∨ 394=394 ∨ 394=650)).rows
  have fee : C=394 := (u.cost_small (by decide)).trans (before_cost
    (by decide : 394 ≤ 122318) (by decide) (s:=0) (by decide +kernel))
  subst C
  have du : D=197 := u.depth
  have wu : W=199 := u.width
  have dv : D'=198 := v.depth
  have wv : W'=198 := v.width
  subst D W D' W'
  exact ⟨x,y,u,v,pair⟩

theorem at650 :
    ∃ x y, Row 650 234062 (-1) x 655 328 329 ∧
      Row 650 290875 (-2) y 655 328 329 ∧ Paired 650 329 x y := by
  obtain ⟨C,D,W,D',W',x,y,u,v,_,_,pair⟩ :=
    (straight (by decide : 650=138 ∨ 650=394 ∨ 650=650)).rows
  have fee : C=655 := (u.cost_small (by decide)).trans (before_cost
    (by decide : 650 ≤ 234062) (by decide) (s:=5) (by decide +kernel))
  subst C
  have du : D=328 := u.depth
  have wu : W=329 := u.width
  have dv : D'=328 := v.depth
  have wv : W'=329 := v.width
  subst D W D' W'
  exact ⟨x,y,u,v,pair⟩

end Stripes.Lifted

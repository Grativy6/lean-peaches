import AddressShare

noncomputable section
namespace Stripes.RunMass
open Reflection Run Frequency

variable {n p a d e u v : ℕ}

theorem address_shape (low : 3 ≤ p) (high : p < n) : Shape (address n p) n p := by
  have := Nat.pow_le_pow_right (by decide : 0<2) high.le
  exact ⟨low,high,by unfold address;omega⟩

theorem shape_time (g : Shape a n p) (row : Joined a n d e u v) :
    d=Run.level u a p ∧ d=Run.level v a p := by
  have left := (row.entry u d).mpr ⟨rfl,Or.inl (Nat.mod_eq_of_lt row.left.1.2.1)⟩
  have right := (row.entry v d).mpr ⟨rfl,Or.inr (Nat.mod_eq_of_lt row.right.1.2.1)⟩
  exact ⟨((g.criterion row.lo).mp left).2.1,((g.criterion row.lo).mp right).2.1⟩

theorem growth {j : ℕ} (low : p ≤ j) : 2^p+j ≤ 2^j+p := by
  induction j,low using Nat.le_induction with
  | base => exact le_rfl
  | succ j old ih =>
    have := Nat.two_pow_pos j
    rw [pow_succ]
    omega

theorem bounds (g : Shape a n p) (row : Joined a n d e u v) :
    2^(n-2)+(n+2)/2 ≤ d ∧ d ≤ 2^n := by
  have born := (shape_time g row).1
  have seed := (row.entry u d).mpr ⟨rfl,Or.inl (Nat.mod_eq_of_lt row.left.1.2.1)⟩
  have le := (seed_small seed).1
  have order := Nat.factorization_choose_le_log (n:=u) (k:=a) (p:=2)
  have gap := g.gap
  have len := g.length
  have limit := Nat.log_lt_of_lt_pow (by have := g.size;omega : u≠0) row.left.1.2.1
  have width := row.width
  have add := growth (by omega : p ≤ n-1)
  have full : 2^n=2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have half : 2^(n-1)=2^(n-2)*2 := by rw [← pow_succ,show n-2+1=n-1 by omega]
  have high := Nat.lt_two_pow_self (n:=p)
  have := g.form
  unfold Run.level Run.cost at born
  omega

/-- The actual splitting depth. Values for invalid n,p do not enter
    any of the sums. -/
def depth (n p : ℕ) : ℕ :=
  if h : 3 ≤ p ∧ p < n then (joined (address_shape h.1 h.2)).choose else 0

def rate (n p : ℕ) := (losing (address n p) (depth n p)).card

theorem at_depth (low : 3 ≤ p) (high : p < n) :
    ∃ e u v, Joined (address n p) n (depth n p) e u v := by
  rw [depth,dite_eq_left ⟨low,high⟩]
  exact (joined (address_shape low high)).choose_spec

theorem span (low : 3 ≤ p) (high : p < n) :
    2^(n-2)+(n+2)/2 ≤ depth n p ∧ depth n p ≤ 2^n ∧
      (rate n p=4 ∨ rate n p=6) := by
  obtain ⟨e,u,v,row⟩ := at_depth low high
  have g := address_shape low high
  exact ⟨(bounds g row).1,(bounds g row).2,
    (Reflection.count g row).imp (fun h => h.2.2.2) (fun h => h.2.2.2)⟩

theorem rate_eq (low : 3 ≤ p) (high : p < n) (entry : Qualifies u (address n p) p)
    (even : u%2=0) :
    depth n p=Run.level u (address n p) p ∧
    rate n p=if Run.width u (address n p) p=depth n p-1 then 4 else 6 := by
  obtain ⟨e,x,y,row⟩ := at_depth low high
  have g := address_shape low high
  have shared : x%2=u%2 := row.left.1.2.2.1.trans even.symm
  have atX := (row.entry x _).mpr ⟨rfl,Or.inl (Nat.mod_eq_of_lt row.left.1.2.1)⟩
  obtain ⟨le,atD,linear⟩ := (g.criterion row.lo).mp atX
  have one : Qualifies x (address n p) p := ⟨le,linear⟩
  have step := (g.equivalent g.all_rows one shared).mp entry
  have bill := (g.accept g.all_rows one step).1
  have fixed : depth n p=Run.level u (address n p) p := by rw [atD,Run.level,Run.level,bill]
  have w : Run.width x (address n p) p=e := by
    have first := g.input_class g.all_rows one
    have same (k : ℕ) (parity : k%2=0) :
        k%2^e=x ↔ k%2^Run.width x (address n p) p=x%2^Run.width x (address n p) p := by
      have h := row.left.1.2.2.2 k (depth n p) parity
      have j := first.2.2.2 k (depth n p) (parity.trans even.symm |>.trans shared.symm)
      rw [← atD] at j
      simpa using h.symm.trans j
    have pos := first.1
    have odd := row.left.1.2.2.1
    have later := row.left.1.1
    by_contra! ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have par : (x+2^Run.width x (address n p) p)%2=0 := by
        have h := dvd_pow_self 2 (by omega : Run.width x (address n p) p ≠ 0)
        omega
      have rem := (same _ par).mpr (Nat.add_mod_right _ _)
      have diff : x ≡ x+2^Run.width x (address n p) p [MOD 2^e] :=
        (Nat.mod_eq_of_lt row.left.1.2.1).trans rem.symm
      have dv := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp diff
      rw [Nat.add_sub_cancel_left] at dv
      have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp dv
      omega
    · have par : (x+2^e)%2=0 := by
        have h := dvd_pow_self 2 (by omega : e≠0)
        omega
      have rem := (same _ par).mp ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt row.left.1.2.1))
      have diff : x ≡ x+2^e [MOD 2^Run.width x (address n p) p] := rem.symm
      have dv := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp diff
      rw [Nat.add_sub_cancel_left] at dv
      have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp dv
      omega
  refine ⟨fixed,?_⟩
  have ws := g.compare g.all_rows one entry shared
  have old := row.start
  rw [← ws,w,rate]
  rcases Reflection.count g row with full|part
  · rw [ite_eq_left full.1,full.2.2.2]
  · rw [ite_eq_right (by have := part.1;omega),part.2.2.2]

end Stripes.RunMass

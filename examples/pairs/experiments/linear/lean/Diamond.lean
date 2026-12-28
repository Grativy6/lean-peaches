import LastCrate

namespace Roster

-- L is one more than the loss allowance. The median is floor(h/2).
def gap (x y : Nat) := (x-y)+(y-x)
def marks (L h : Nat) := h*L-h*h/2
def height (d n : Nat) := min n (d+1)
def price (d n : Nat) := marks (d+1) (height d n)
def width (L c j : Nat) := L-2*gap j c
def waste (c : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => waste c j+2*gap j c
def cells (L c : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => cells L c j+width L c j

variable {i j x y a b k h L c : Nat}

theorem leftSum (le : i≤c) : waste c i+i*i=i*(2*c+1) := by
  induction i with
  | zero => simp [waste]
  | succ i ih =>
    have p := ih (by omega)
    rw [waste,Nat.succ_mul i (i+1),Nat.mul_succ i i,Nat.succ_mul i (2*c+1)]
    unfold gap;omega

theorem rightSum (c j : Nat) : waste c (c+j)+j=c*c+c+j*j := by
  induction j with
  | zero =>
    have p := leftSum (Nat.le_refl c)
    have : c*(2*c+1)=c*c+c*c+c := by grind
    simp only [Nat.add_zero,Nat.mul_zero];omega
  | succ j ih =>
    rw [←Nat.add_assoc c j 1,waste,Nat.succ_mul j (j+1),Nat.mul_succ j j]
    unfold gap;omega

theorem clipped (h : Nat) : waste (h/2) h=h*h/2 := by
  let t := h/2
  change waste t h=_
  have order : h=t+t ∨ h=t+(t+1) := by dsimp [t];omega
  rcases order with eq|eq
  · rw [eq]
    have := rightSum t t
    have : (t+t)*(t+t)=4*(t*t) := by grind
    omega
  · rw [eq]
    have := rightSum t (t+1)
    have : (t+(t+1))*(t+(t+1))=4*(t*t)+4*t+1 := by grind
    have : (t+1)*(t+1)=t*t+2*t+1 := by grind
    omega

theorem countRows (cap : h≤L) (le : j≤h) :
    cells L (h/2) j + waste (h/2) j=j*L := by
  induction j with
  | zero => simp [waste,cells]
  | succ j ih =>
    have p := ih (by omega)
    rw [cells,waste,Nat.succ_mul j L];unfold width gap;omega

theorem area (cap : h≤L) : cells L (h/2) h=marks L h := by
  have h1 := countRows cap (Nat.le_refl h)
  rw [clipped] at h1;unfold marks;omega

def inside (L c x y : Nat) := gap y c≤x ∧ x+gap y c<L
def locate (L c k : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | j+1 => if k<cells L c j then locate L c k j
    else (gap j c+(k-cells L c j),j)

theorem found (h : k<cells L c j) :
    let u := locate L c k j
    u.2<j ∧ inside L c u.1 u.2 ∧ k+gap u.2 c=cells L c u.2+u.1 := by
  induction j with
  | zero => simp [cells] at h
  | succ j ih =>
    rw [locate];dsimp only;split
    · rename_i lt
      obtain ⟨a,b,d⟩ := ih lt
      exact ⟨by omega,b,d⟩
    · rw [cells,width] at h
      dsimp only [inside];omega

theorem near (left : inside L c x y) (right : inside L c a b) :
    gap x a+gap y b<L := by
  unfold inside gap at left right;unfold gap;omega

def point (L h k : Nat) := locate L (h/2) k h
theorem counted (cap : h≤L) (lt : k<marks L h) :
    let u := point L h k
    u.2<h ∧ inside L (h/2) u.1 u.2 ∧ k+gap u.2 (h/2)=cells L (h/2) u.2+u.1 := by
  rw [←area cap] at lt;exact found lt

theorem distinct (cap : h≤L) (li : i<marks L h) (lj : j<marks L h)
    (eq : point L h i=point L h j) : i=j := by
  have p := (counted cap li).2.2
  rw [eq] at p
  have := (counted cap lj).2.2
  omega

end Roster

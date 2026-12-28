import OneScale

/- One common price for a block of k*u binary places. All roundings are up.
   Optimality here is relative to the displayed budget, including cutoff k. -/
namespace Ticket
open Window.Shorter
variable {k u c : ℕ}

def need (k u : ℕ) := (8*k+17)*u+10*cutoff k
def charge (k u : ℕ) := (need k u+9)/10
def offer (c k u : ℕ) := (c*(k*u)+31)/32
def grade (k : ℕ) :=
  if k<20 then 31 else if k<31 then 30 else if k<64 then 29
  else if k<33554432 then 28 else 27

def margin (x y c : ℤ) :=
  (10*c*x-32*(8*x+17))*((48*y+128)*x+6*y+24) - 320*((y+4)*x+4)*(2*x-1)

private theorem enough28 (x y : ℤ) (a : 64≤x) (b : 6≤y) : 0≤margin x y 28 := by
  let X := x-64
  let Y := y-6
  have hx : 0≤X := by unfold X;omega
  have hy : 0≤Y := by unfold Y;omega
  rw [show margin x y 28 = 3584*X^2+234528*X+298368+
    Y*(512*X^2+39888*X+452416) by unfold margin X Y;ring]
  positivity

private theorem enough27 (x y : ℤ) (a : 33554432≤x) (b : 25≤y) : 0≤margin x y 27 := by
  let X := x-33554432
  let Y := y-25
  have hx : 0≤X := by unfold X;omega
  have hy : 0≤Y := by unfold Y;omega
  rw [show margin x y 27 = 32*X^2+2146770372*X+36004863447831360+
    Y*(32*X^2+2147457940*X+36027934401622848) by unfold margin X Y;ring]
  positivity

private theorem short27 (x y : ℤ) (a : 0≤x) (b : 0≤y) (lo : y≤24) :
    margin x y 27 < -310 := by
  rw [show margin x y 27 = -((24-y)*32*x^2+(25708*y+70576)*x+3264*y+11776)
    by unfold margin;ring]
  have : 0 ≤ (24-y)*32*x^2+(25708*y+70576)*x+3264*y := by
    have : 0≤24-y := by omega
    positivity
  omega

private theorem short26 (x y : ℤ) (a : 0≤x) (b : 0≤y) : margin x y 26 < -310 := by
  rw [show margin x y 26 = -((448*y+2048)*x^2+(25768*y+70816)*x+3264*y+11776)
    by unfold margin;ring]
  have : 0 ≤ (448*y+2048)*x^2+(25768*y+70816)*x+3264*y := by positivity
  omega

theorem steps (hk : 16≤k) :
    0≤margin k k.log2 (grade k) ∧ margin k k.log2 (↑(grade k) - 1) < -310 := by
  by_cases h : k<64
  · have test : ∀ i : Fin 64, 16 ≤ i.val →
        0≤margin i.val i.val.log2 (grade i.val) ∧
        margin i.val i.val.log2 (↑(grade i.val)-1) < -310 := by decide +kernel
    exact test ⟨k,h⟩ hk
  have high : 6≤k.log2 := (Nat.le_log2 (by omega : k≠0)).mpr (by omega)
  have big : 25≤k.log2 ↔ 33554432≤k := Nat.le_log2 (by omega : k≠0)
  by_cases q : k<33554432
  · rw [show grade k=28 by unfold grade;split_ifs <;> omega]
    exact ⟨enough28 _ _ (by omega) (by omega),short27 _ _ (by omega) (by omega) (by omega)⟩
  · rw [show grade k=27 by unfold grade;split_ifs <;> omega]
    exact ⟨enough27 _ _ (by omega) (by omega),short26 _ _ (by omega) (by omega)⟩

private theorem at_start (hk : 16≤k) :
    32*need k (start k)≤10*(grade k*(k*start k)) ∧
    10*((grade k-1)*(k*start k)+31)<32*need k (start k) := by
  have p : 1≤grade k := by unfold grade;split_ifs <;> omega
  obtain ⟨a,b⟩ := steps hk
  unfold margin at a b
  unfold need start cutoff rate Window.Slots.samples
  zify [show 1≤2*k by omega,p]
  constructor
  · linarith only [a]
  · linarith only [b]

theorem tariff (hk : 16≤k) (h : start k≤u) : charge k u ≤ offer (grade k) k u := by
  have g : 27≤grade k := by unfold grade;split_ifs <;> omega
  have a := (at_start hk).1
  unfold need at a
  have r : 32*(8*k+17)≤10*(grade k*k) := by
    have p := Nat.mul_le_mul_right k g
    have s : 39≤k ∨ 29≤grade k := by unfold grade;split_ifs <;> omega
    rcases s with s|s
    · omega
    · have := Nat.mul_le_mul_right k s
      omega
  have v : 32*need k u≤10*(grade k*(k*u)) := by
    unfold need
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith only [a,Nat.mul_le_mul_right t r]
  unfold charge offer
  omega

theorem cost_iff (hk : 16≤k) :
    (∀ v, start k≤v → charge k v ≤ offer c k v) ↔ grade k≤c := by
  constructor
  · intro h
    by_contra! e
    have m := Nat.mul_le_mul_right (k*start k) (show c≤grade k-1 by omega)
    have r := (at_start hk).2
    have t := h _ le_rfl
    unfold charge offer at t
    omega
  · intro p v h
    apply (tariff hk h).trans
    unfold offer
    have := Nat.mul_le_mul_right (k*v) p
    omega

end Ticket

import clients.BitGrid

/-! The parity form is a loop count plus twice the signed number of
unordered edges. A vertex is retained when its Möbius value is nonzero.
All functions below are finite integer calculations. -/
namespace CleanPeaches.ParityGraph
open ArithmeticFunction Finset BinaryMatrix

abbrev Edge := ℕ × ℕ

def labels (H : ℕ) := Ioc 0 H

def edges (H n : ℕ) : Finset Edge :=
  ((labels H) ×ˢ (labels H)).filter fun p ↦
    p.1 < p.2 ∧ moebius p.1 ≠ 0 ∧ moebius p.2 ≠ 0 ∧ entry p.1 p.2 n = 1

def sign (S : Finset ℕ) (d : ℕ) : ℤ := if d ∈ S then -1 else 1

def actual (H : ℕ) := (labels H).filter fun i ↦ moebius i < 0

def product (S : Finset ℕ) (e : Edge) := sign S e.1 * sign S e.2

def imbalance (G : Finset Edge) (S : Finset ℕ) := ∑ e ∈ G, product S e

def score (H n : ℕ) := imbalance (edges H n) (actual H)

def diag (H n : ℕ) : ℤ :=
  ∑ i ∈ labels H, moebius i * moebius i * entry i i n

theorem product_sq (S : Finset ℕ) (e : Edge) : product S e ^ 2 = 1 := by
  unfold product sign
  split <;> split <;> norm_num

theorem actual_sign {H i : ℕ} (mem : i ∈ labels H) (nz : moebius i ≠ 0) :
    sign (actual H) i = moebius i := by
  have u := abs_le.mp (abs_moebius_le_one (n:=i))
  simp only [sign,actual,mem_filter,mem,true_and]
  split <;> omega

theorem upper (H n : ℕ) :
    score H n = ∑ i ∈ labels H, ∑ j ∈ labels H,
      if i < j then moebius i * moebius j * (entry i j n:ℤ) else 0 := by
  rw [score,imbalance,edges,sum_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  dsimp only [product]
  by_cases ij : i < j
  · by_cases a : moebius i = 0
    · simp [a]
    by_cases b : moebius j = 0
    · simp [b]
    rcases bit i j n with e|e <;> simp [ij,a,b,e,actual_sign hi a,actual_sign hj b]
  · simp [ij]

theorem split (H n : ℕ) : read H n = diag H n + 2 * score H n := by
  let f (i j : ℕ) := if i < j then moebius i * moebius j * (entry i j n:ℤ) else 0
  have equal (i j : ℕ) : moebius i * moebius j * (entry i j n:ℤ) =
      (if i = j then moebius i * moebius i * (entry i i n:ℤ) else 0) + f i j + f j i := by
    rcases lt_trichotomy i j with ij|eq|ji
    · simp [f,ij,ij.ne,not_lt.mpr ij.le]
    · subst j;simp [f]
    · simp [f,ji,ji.ne',not_lt.mpr ji.le,entry,mul_comm i j,mul_comm (moebius i)]
  have back : (∑ i ∈ labels H, ∑ j ∈ labels H, f j i) = score H n := by rw [sum_comm,upper]
  have direct : (∑ i ∈ labels H, ∑ j ∈ labels H, f i j) = score H n := (upper H n).symm
  have loops : (∑ i ∈ labels H, ∑ j ∈ labels H,
      if i=j then moebius i * moebius i * (entry i i n:ℤ) else 0) = diag H n := by
    apply sum_congr rfl
    intro i hi
    rw [sum_ite_eq,ite_eq_left hi]
  change (∑ i ∈ labels H, ∑ j ∈ labels H, moebius i*moebius j*(entry i j n:ℤ)) = _
  rw [sum_congr rfl (fun i _ ↦ sum_congr rfl (fun j _ ↦ equal i j))]
  simp only [sum_add_distrib,loops,direct,back,two_mul,add_assoc]

theorem loops (H n : ℕ) : 0 ≤ diag H n ∧ diag H n ≤ H := by
  have one (i : ℕ) : moebius i * moebius i * (entry i i n:ℤ) = 0 ∨
      moebius i * moebius i * (entry i i n:ℤ) = 1 := by
    rw [← sq,moebius_sq]
    rcases bit i i n with z|z <;> split <;> simp [z]
  refine ⟨sum_nonneg fun i _ ↦ by have := one i;omega,?_⟩
  have h := sum_le_card_nsmul (labels H) (fun i ↦ moebius i * moebius i * (entry i i n:ℤ)) 1
    (fun i _ ↦ by have := one i;omega)
  simpa [diag,labels] using h

end CleanPeaches.ParityGraph

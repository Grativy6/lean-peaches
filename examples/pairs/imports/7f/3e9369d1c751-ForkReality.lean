import ForkRead

noncomputable section
namespace ForkRead
open Stripes Stripes.View Stripes.Density Stripes.Frequency Stripes.Tree Window.Settling

def address (j : ℕ) := A+2^47*j
def audit (t : ℕ) := accept (input t) A 47 98 143 (1+t%2) 50 (address t)

set_option maxHeartbeats 3000000 in
theorem checked : (List.range 8).all audit=true := by decide +kernel

theorem positions (t j : ℕ) (T : t<8) (J : j<8) :
    size (input t) (address j) 50 = if j=t ∨ 2*j<t then 1 else 0 := by
  have act := List.all_eq_true.mp checked t (List.mem_range.mpr T)
  simp only [audit,accept,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at act
  obtain ⟨⟨⟨⟨pos,min,lo,wide,le,_,_⟩,price⟩,pass⟩,claim⟩ := act
  have e := jet_layer pass pos min
  have nz : 1+t%2 ≠ 0 := by omega
  rw [ite_eq_right nz] at e price
  obtain ⟨⟨limit,rem,_⟩,witness⟩ := claim.resolve_left nz
  have bound : address j < 2^50 := by unfold address A;omega
  have fit : address j % 2^47 = A := by rw [address,Nat.add_mul_mod_self_left];decide
  obtain ⟨u,hu,g⟩ := linear_refine e (short_word lo limit) (old_word rem witness)
      (short_word lo bound)
  rw [descendant _ lo fit] at g
  rw [size_eq,final_degree bound wide (descend_ready lo fit g (by omega)) le,g.degree]
  have both : address j/2^47=address t/2^47 ↔ j=t := by unfold address A;omega
  have later : 98<address j ∧ address j ≤ input t ↔ 2*j<t := by unfold address A input B;omega
  simp only [both,later]
  split_ifs <;> omega

theorem actual (t j : ℕ) (T : t<8) (J : j<8) :
    roots (input t) (address j) 50 = if j=t ∨ 2*j<t then 1 else 0 := by
  have p := positions t j T J
  have h : size (input t) (address j) 50 ≤ 1 := by rw [p];split <;> decide
  exact (Stripes.Parity.exact_at_one h).trans p

theorem roots_step (k a d : ℕ) :
    roots k a d = roots k a (d+1)+roots k (a+2^d) (d+1) := by
  simpa only [roots,disk,nesting,mul_zero,mul_one,add_zero] using
    Stripes.Parity.exact_step (disk k a d)

def score (t j : ℕ) := if j=t ∨ 2*j<t then 1 else 0

theorem columns (t j : ℕ) (T : t<8) (J : j<2) :
    roots (input t) (address j) 48 =
      score t j+score t (j+4)+(score t (j+2)+score t (j+6)) := by
  rw [roots_step,roots_step _ _ 49,roots_step _ _ 49]
  rw [show address j+2^48+2^49=address (j+6) by unfold address;ring,
    show address j+2^49=address (j+4) by unfold address;ring,
    show address j+2^48=address (j+2) by unfold address;ring]
  rw [actual t j T (by omega),actual t (j+4) T (by omega),actual t (j+2) T (by omega),
    actual t (j+6) T (by omega)]
  rfl

theorem observed (t : ℕ) (T : t<8) :
    roots (input t) A 48=codeL t ∧ roots (input t) R 48=codeR t := by
  have f : (List.range 8).all (fun u => decide
      (score u 0+score u 4+(score u 2+score u 6)=codeL u ∧
       score u 1+score u 5+(score u 3+score u 7)=codeR u))=true := by decide +kernel
  have p := of_decide_eq_true (List.all_eq_true.mp f t (List.mem_range.mpr T))
  exact ⟨(columns t 0 T (by decide)).trans p.1,(columns t 1 T (by decide)).trans p.2⟩

end ForkRead

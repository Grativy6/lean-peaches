import BeyondThirtyEight

noncomputable section
namespace Stripes.Deep
open Stripes.Continue

def score (b t g w z : ℕ) := total b 10 7 1 1 t g w=z
def lane (b : ℕ) := b=59 ∨ b=78

theorem launch (b : ℕ) (h : lane b) : Transfer b 10 4 3 7 := by
  apply ten.mpr
  rcases h with rfl|rfl <;> decide

theorem first_cost (b g w : ℕ) (h : lane b) :
    score b 1 g w (2*g+2*w) := by
  have r : Reach 7 3 2 127 := reach_of_lt (launch _ h) (by decide)
  have go : ¬stops b 10 7 3 127 1 1 := by
    rcases h with rfl|rfl
    · exact starts.2.1
    · exact starts.2.2.1
  obtain ⟨_,_,_,_,_,_,_,p⟩ := grow_count (initial (launch _ h) b rfl) r go
  unfold score
  rw [p 0 g w,empty_count,empty_count]
  ring

def atWord (b t i : ℕ) := watch (b+i*128) 10 7 1 1 t

theorem stable_ending (b t i j : ℕ) (H : lane b) (limit : t≤41) :
    atWord b t (i+4^t*j) = atWord b t i := by
  have tr := launch b H
  have here : Live (b+i*128) 10 4 3 7 1 1 := by
    apply initial tr
    rw [Nat.mul_comm i]
    exact Nat.add_mul_mod_self_left _ _ _
  have r : Wider 10 7 3 (1+t) 127 :=
    ⟨by decide,by decide,.inr ⟨rfl,rfl,rfl,rfl,by omega⟩⟩
  apply here.agree_wide r
  rw [widthAt,show (1+t-1)=t by omega,pow_add,pow_mul]
  rw [show b+(i+4^t*j)*128=b+i*128+(2^7*(2^2)^t)*j by norm_num;ring,
      Nat.add_mul_mod_self_left]

def work (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => work b t+4*total b 10 7 1 1 t 0 1

theorem two (b : ℕ) (h : lane b) : work b 2=12 := by
  rw [work,work,work,empty_count]
  have C := first_cost b 0 1 h
  unfold score at C
  rw [C]

theorem stop_cost (t : ℕ) (lo : 2≤t) : work 59 t=12 := by
  induction t,lo using Nat.le_induction with
  | base => exact two _ (Or.inl rfl)
  | succ t e ih =>
    have H := untouched t 0 1 e
    rw [work,ih]
    omega

theorem regular_cost (t : ℕ) (lo : 2≤t) (hi : t≤42) : work 78 t+20=16*t := by
  induction t,lo using Nat.le_induction with
  | base => rw [two _ (Or.inr rfl)]
  | succ t e ih =>
    have H := four_left t 0 1 e (by omega)
    rw [work]
    have := ih (by omega)
    omega

theorem bill (t : ℕ) (lo : 2≤t) (hi : t≤42) : work 59 t+work 78 t+8=16*t := by
  rw [stop_cost t lo]
  have := regular_cost t lo hi
  omega

end Stripes.Deep

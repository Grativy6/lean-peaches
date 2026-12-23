import CountTiles
namespace Window.Nineteen
open Finset
noncomputable section

def sqCount (d : ℕ) := tally (19^d) (fun x => square d x)

theorem digit_nat (x : ℕ) : digit x=x%19 := by
  unfold digit
  omega

theorem lit : tally 19 (fun i => i∈bright)=9 := by
  rw [set_count bright (by decide +kernel)]
  decide +kernel

theorem base_counts : sqCount 0=1 ∧ sqCount 1=10 := by
  constructor
  · have eq : group (19^0) (fun x => square 0 x)=range 1 := by
      ext;simp [item,all_zero]
    rw [sqCount,tally,eq,card_range]
  · have eq : group (19^1) (fun x => square 1 x)=insert 0 bright := by
      ext i
      rw [item,single,digit_nat,mem_insert,pow_one]
      have lt : ∀ x∈bright, x<19 := by decide +kernel
      by_cases small : i<19
      · rw [and_iff_right small,Nat.mod_eq_of_lt small]
        exact or_congr (by omega) Iff.rfl
      · have h : i∉bright := fun e => small (lt i e)
        simp [small,h,show i≠0 by omega]
    rw [sqCount,tally,eq]
    decide +kernel

theorem peel (d n : ℕ) :
    square (d+2) n ↔ n%19 ∈ bright ∨ n%361=0 ∧ square d (n/361 : ℕ) := by
  by_cases hit : (19:ℤ)∣(n:ℤ)
  · have u : n%19=0 := by omega
    have e : 0∉bright := by decide +kernel
    rw [square_drop _ _ hit,u,or_iff_right e]
    have a : ((n/361:ℕ):ℤ)=(n:ℤ)/361 := by omega
    rw [a]
    exact and_congr (by omega) Iff.rfl
  · have no : n%361≠0 := by omega
    rw [unit_square hit,digit_nat,or_iff_left (fun x => no x.1)]

theorem sq_rec (d : ℕ) :
    sqCount (d+2)=9*19^(d+1)+sqCount d := by
  let R := fun n : ℕ => n%19∈bright
  let T := fun n : ℕ => n%361=0 ∧ square d (n/361:ℕ)
  have sep : ∀ n, R n → ¬T n := by
    intro n bright' h
    have div := h.1
    have e : n%19=0 := by omega
    unfold R at bright'
    exact (by decide : 0∉bright) (e ▸ bright')
  have a : tally (19^(d+2)) R=9*19^(d+1) := by
    rw [pow_succ',by_digit 19 _ (by decide) (fun i => i∈bright),lit]
  have b : tally (19^(d+2)) T=sqCount d := by
    rw [show (19:ℕ)^(d+2)=361*19^d by rw [pow_add,mul_comm];norm_num]
    exact one_tile 361 _ 0 (by decide) (fun x => square d x)
  rw [sqCount,same_tally (Q:=fun i => R i ∨ T i) (fun i _ => peel d i),separate _ R T sep,a,b]

theorem squares_exact (d : ℕ) :
    40*sqCount d=19^(d+1)+(if d%2=0 then 21 else 39) := by
  induction d using Nat.twoStepInduction with
  | zero => rw [base_counts.1];decide
  | one => rw [base_counts.2];decide
  | more d ih _ =>
    rw [sq_rec,show (d+2)%2=d%2 by omega,show (19:ℕ)^(d+2+1)=19^(d+1)*361 by
      rw [show d+2+1=d+1+2 by omega,pow_add];norm_num]
    omega

end
end Window.Nineteen

import BeyondAudit
import SquareAverage
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

variable {R k n L s b : ℕ}

theorem short_price (big : 2≤R) : Price R (2^(12*R)) := by
  rw [show 12*R=4*R*3 by omega,pow_mul]
  intro a t u spec
  apply Filtering.local_sieve (s:=a-1) big
  intro p hp
  obtain ⟨pr,gt,l,r⟩ := spec p hp
  have pos := pr.pos
  have le : 2^(4*R)≤((2:ℕ)^(4*R))^3 :=
    Nat.le_self_pow (by decide) _
  exact ⟨pr,le.trans_lt gt,by omega,by omega⟩

def bandBits (s : ℕ) := 14 + 2*s
def factor (s : ℕ) := 10*(bandBits s+2)
def error (s : ℕ) := 2^(12*factor s)
def budgetBits (s : ℕ) := 1928+242*s
def onset (s : ℕ) := 2^budgetBits s

theorem span_exact (s : ℕ) :
    16384*(2^s*2^s) = 2^bandBits s := by
  rw [bandBits,pow_add,mul_comm 2 s,pow_mul,pow_two];rfl

theorem reserve_limit (s : ℕ) :
    128*(error s+1)*(2^s*2^s) ≤ onset s := by
  have pos : 1≤error s := Nat.two_pow_pos _
  calc
    _ ≤ 128*(2*error s)*(2^s*2^s) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2^8*2^(12*factor s)*2^(s+s) := by rw [pow_add _ s,error];ring
    _ = _ := by
      rw [←pow_add,←pow_add,onset]
      exact congrArg (fun e : ℕ => 2^e) (by unfold budgetBits factor bandBits;omega)

theorem slopes_small (s : ℕ) :
    2*move (2^s)*fall (2^s)≤onset s := by
  calc
    _ = 2^(29+4*s) := by
      rw [move,fall,move,pow_add,mul_comm 4 s,pow_mul];ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold budgetBits;omega)

theorem time_ready (tall : onset s≤L) : Budget (2^s) (bandBits s) (error s) L := by
  have big : 2≤factor s := by unfold factor;omega
  have wide : 2^9≤onset s :=
    Nat.pow_le_pow_right (by decide) (by unfold budgetBits;omega)
  exact ⟨Nat.two_pow_pos _,by omega,(span_exact _).le,short_price big,
    (reserve_limit s).trans tall,(slopes_small s).trans tall⟩

theorem scale_ready (big : onset s≤k) :
    error s≤k ∧ 128≤k ∧ 128^3*(2^s*2^s)≤k := by
  have l := (reserve_limit s).trans big
  have grow := Nat.le_mul_of_pos_right (128*(error s+1))
    (Nat.mul_pos (Nat.two_pow_pos s) (Nat.two_pow_pos s))
  have h : 128^3*(2^s*2^s)=2^(21+(s+s)) := by
    rw [pow_add (2:ℕ) 21,pow_add];rfl
  refine ⟨by omega,by omega,?_⟩
  rw [h]
  exact (Nat.pow_le_pow_right (by decide : 0<2)
    (by unfold budgetBits;omega : 21+(s+s)≤budgetBits s)).trans big

theorem clock_scale (tall : onset s≤n.log2+1) (wide : onset s≤k) (ok : Later k n b) :
    (2^s*k)^2≤n := by
  obtain ⟨qk,lo,abundant⟩ := scale_ready wide
  have past := ok.past
  exact (time_ready tall).cross (use_scale n (by omega)) ok qk lo abundant rfl

end Window.Beyond

import RepeatBlock
import FlowTotal

noncomputable section
namespace Stripes.Mass
open Finset Polynomial Density Frequency Phase Window.Settling Window.Roots
open scoped Classical

variable {b a p : ℕ}

def key (b a : ℕ) := a%2^horizon b

def allSlots (b : ℕ) := occupied (cleared b) (horizon b)

def finalWord (b : ℕ) := 2^horizon b-1

def slots (b : ℕ) :=
  if Odd b then (allSlots b).erase (finalWord b) else allSlots b

theorem number (b : ℕ) : (allSlots b).card=(places b).card := by
  have total := Flow.remaining b (horizon b)
  have exactCount := total_loss b
  have equal : (allSlots b).card=Flow.level (horizon b) (fun a => size b a (horizon b)) := by
    rw [allSlots,occupied,card_filter,Flow.level]
    apply sum_congr rfl
    intro i hi
    have := thin_by_horizon b i (mem_range.mp hi)
    unfold size disk
    split <;> omega
  rw [equal]
  unfold Flow.spent at total
  omega

theorem detected (b : ℕ) (price : Slide.old b p a)
    (high : horizon b*b < p) : key b a ∈ allSlots b := by
  have layer : Layer (cleared b) 0 b := by
    obtain ⟨mon,deg⟩ := cleared_degree b
    exact ⟨cleared b,by simp,(mon.map _).ne_zero,(mon.natDegree_map red).trans deg⟩
  have low := Nat.mod_lt a (Nat.two_pow_pos (horizon b))
  refine mem_filter.mpr ⟨mem_range.mpr low,?_⟩
  obtain ⟨v,j,g,cost,_⟩ := Frequency.content_bound layer (horizon b) low
  rw [key,g.degree]
  by_contra! small
  have value := unit_eval (show Layer (onDisk (a%2^horizon b) (horizon b) (cleared b)) v 0 by
    rwa [Nat.eq_zero_of_le_zero small] at g) (a/2^horizon b)
  rw [onDisk,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,
    show ((a%2^horizon b:ℕ):ℤ)+2^horizon b*((a/2^horizon b:ℕ):ℤ)=(a:ℤ) by
      exact_mod_cast Nat.mod_add_div a (2^horizon b)] at value
  have := value.le price
  omega

theorem minus_identity (odd : Odd b) : (cleared b).eval (-1)=0 := by
  obtain ⟨j,rfl⟩ := odd
  have root := Phase.odd_root j
  have eq := Polynomial.eval₂_at_apply (p:=cleared (2*j+1)) (Int.castRingHom ℂ) (-1)
  change eval₂ (Int.castRingHom ℂ) (-1) (cleared (2*j+1))=0 at root
  rw [map_neg,map_one,root] at eq
  change (0:ℂ)=(((cleared (2*j+1)).eval (-1):ℤ):ℂ) at eq
  exact_mod_cast eq.symm

theorem last_slot (odd : Odd b) : finalWord b ∈ allSlots b := by
  have pow := Nat.two_pow_pos (horizon b)
  have lt : finalWord b < 2^horizon b := by unfold finalWord;omega
  refine mem_filter.mpr ⟨mem_range.mpr lt,?_⟩
  have hit : (onDisk (finalWord b) (horizon b) (cleared b)).eval (-1)=0 := by
    have eq : (finalWord b:ℤ)+2^horizon b*(-1)= -1 := by
      rw [finalWord,Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      ring
    rw [onDisk,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,eq,minus_identity odd]
  by_contra! low
  obtain ⟨h,g⟩ := disk_spec b (finalWord b) (horizon b)
  have none : size b (finalWord b) (horizon b)=0 := Nat.eq_zero_of_le_zero low
  rw [none] at g
  obtain ⟨Q,eq,nz,deg⟩ := g
  change (disk b (finalWord b) (horizon b)).eval (-1)=0 at hit
  rw [eq,eval_mul,eval_C] at hit
  have zero := (mul_eq_zero.mp hit).resolve_left (by positivity)
  have z := congrArg red zero
  rw [← eval_map_apply,eq_C_of_natDegree_eq_zero deg,eval_C,map_zero red] at z
  exact nz ((eq_C_of_natDegree_eq_zero deg).trans (by rw [z,map_zero C]))

theorem slot_count (b : ℕ) :
    (slots b).card = (places b).card - b%2 := by
  unfold slots
  split
  · rename_i h
    rw [card_erase_of_mem (last_slot h),number,Nat.odd_iff.mp h]
  · rename_i h
    rw [Nat.odd_iff] at h
    rw [number]
    omega

end Stripes.Mass

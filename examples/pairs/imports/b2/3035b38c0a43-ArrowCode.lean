import ArrowFrame

noncomputable section
namespace Marked
open Twelve

-- The length argument of Twelve.realize works on every frame.
theorem every {A B : Space} (F : Frame A B) :
    ∀ t ∈ arrows, norm (actual A B t) = target / 144 := by
  obtain ⟨ah,bh,a,b,c⟩ := F
  have ch : horizontal (-A-B) := by
    simp [horizontal] at ah bh ⊢
    linarith
  have A0 := diagonal_norm u A ah a
  have B0 := diagonal_norm v B bh b
  have C0 := diagonal_norm w (-A-B) ch c
  simp only [sub_eq_add_neg] at C0
  intro t ht
  unfold actual
  rw [scale_norm]
  suffices norm (openMark A B t)=target by rw [this]; ring
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have q := List.all_eq_true.mp first_six.1 v hv
    have g : mag v=(360,72,0,0) := by simpa using q
    simp only [openMark,just,Int.cast_zero,zero_smul,add_zero,reads_norm,g]
    norm_num [value,target]
  · simp [extra] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [openMark,add_assoc] <;>
      first | exact A0.1 | exact A0.2 | exact B0.1 | exact B0.2 | exact C0.1 | exact C0.2

def bit (m i : ℕ) : ℤ := if m.testBit i then 1 else 0

def code (g : ℕ → ℤ) : Mark :=
  let r := g 6 - g 7
  let s := g 8 - g 9
  let t := g 10 - g 11
  let h := 3*r-2*s-t
  let d := 3*r+6*s+3*t
  (((12*(-g 2+g 3)+6*(-g 4+g 5)+d, 6*(-g 4+g 5)-h, h),
    (6*(g 0+g 1)+12*(g 4+g 5)+d, 6*(g 0+g 1)-h, h),
    (12*(-g 0+g 1)+6*(g 2+g 3)+d, 6*(g 2+g 3)-h, h)),
    g 6+g 7-g 10-g 11, g 8+g 9-g 10-g 11)

def units (k : ℤ) (x : C) : C := (k*x.1,k*x.2.1,k*x.2.2)
def times (k : ℤ) (x : Mark) : Mark :=
  ((units k x.1.1,units k x.1.2.1,units k x.1.2.2),k*x.2.1,k*x.2.2)

set_option maxHeartbeats 2500000
theorem from_arrows (m : ℕ) : selected m = code (bit m) := by
  have step : (fun (a : Mark) (b : Mark × ℕ) => if m.testBit b.2 then sum a b.1 else a) =
      (fun a b => sum a (times (bit m b.2) b.1)) := by
    funext a b
    cases H : m.testBit b.2 <;> simp [bit,H,times,units,sum,add,plus]
  unfold selected
  rw [step]
  change (sum (sum (sum (sum (sum (sum (sum (sum (sum (sum (sum (sum (just (diag z))
      (times (bit m 0) (just (z,f,neg e))))
      (times (bit m 1) (just (z,f,e))))
      (times (bit m 2) (just (neg e,z,f))))
      (times (bit m 3) (just (e,z,f))))
      (times (bit m 4) (just (neg f,e,z))))
      (times (bit m 5) (just (f,e,z))))
      (times (bit m 6) (diag u,1,0)))
      (times (bit m 7) (diag (neg u),1,0)))
      (times (bit m 8) (diag v,0,1)))
      (times (bit m 9) (diag (neg v),0,1)))
      (times (bit m 10) (diag w,-1,-1)))
      (times (bit m 11) (diag (neg w),-1,-1))) = code (bit m)
  simp only [sum,add,plus,times,units,diag,just,z,e,f,u,v,w,neg,code,Prod.mk.injEq]
  refine ⟨⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩,?_,?_⟩ <;> ring

def number (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => number g i + 2^i*g i
theorem recover (m k : ℕ) : number (bit m) k = ↑(m % 2^k) := by
  induction k with
  | zero => simp [number]
  | succ j ih =>
    rw [number,ih,pow_succ,Nat.mod_mul,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    have eq : bit m j = ↑(m/2^j%2) := by
      unfold bit
      rw [Nat.testBit_eq_decide_div_mod_eq]
      split <;> simp_all only [decide_eq_true_eq] <;> omega
    rw [eq]
    rfl
end Marked

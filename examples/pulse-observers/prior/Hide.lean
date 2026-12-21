import Back

/- Exact collision boundary, conditioning on the two inputs. The witness
   uses the nominal apparatus for the first 248 pulses, then one allowed
   offset per possible world. It concerns a reader of the remaining level. -/
noncomputable section
namespace Hide
open Leaky ExamplePrice Tubes Cross Bucket Drain Back

def inside (x y : ℝ) :=
  0.9999995297 ≤ x ∧ x ≤ 0.9999995303 ∧
  1.0000043144 ≤ y ∧ y ≤ 1.0000043151

def flat (_ : ℕ) : ℝ := 1
def x₀ := input 1000 a flat 248
def y₀ := input 1000 b flat 248

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem incoming_check :
    check 1000 0 Gate249.bounds 248 point point = true := by decide +kernel

theorem incoming : inside x₀ y₀ := by
  have nom : wiggle 0 flat := no_wobble 0
  obtain ⟨_,u,v,h,p⟩ := check_ok (by norm_num [lawful,S]) nom nom (init 1000 flat flat)
    incoming_check
  unfold Gate249.bounds at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨j,k⟩,l⟩,m⟩ := h
  have ha : holds (raw splitRate A u) x₀ := raw_ok price_a p.1
  have hb : holds (raw splitRate B v) y₀ := raw_ok price_b p.2
  have a₁ : (999999529700:ℝ) ≤ (raw splitRate A u).l := by exact_mod_cast j
  have a₂ : ((raw splitRate A u).u:ℝ) ≤ 999999530300 := by exact_mod_cast k
  have b₁ : (1000004314400:ℝ) ≤ (raw splitRate B v).l := by exact_mod_cast l
  have b₂ : ((raw splitRate B v).u:ℝ) ≤ 1000004315100 := by exact_mod_cast m
  have left := a₁.trans ha.1
  have right := ha.2.trans a₂
  have low := b₁.trans hb.1
  have high := hb.2.trans b₂
  norm_num only [S,Nat.cast_ofNat] at left right low high
  exact ⟨by linarith only [left],by linarith only [right],
    by linarith only [low],by linarith only [high]⟩

def radius (x y : ℝ) := 999 * (y-x) / 2000

theorem ppm {x y : ℝ} (p : inside x y) :
    0.0000023895 < radius x y ∧ radius x y < 0.0000023904 := by
  obtain ⟨a,b,c,d⟩ := p
  unfold radius
  constructor <;> linarith

theorem touch {x y : ℝ} (p : inside x y) :
    keep 1000 (1-radius x y) x = keep 1000 (1+radius x y) y := by
  obtain ⟨l,u⟩ := ppm p
  obtain ⟨a,b,c,d⟩ := p
  unfold keep release
  rw [max_eq_right (by linarith : 0 ≤ x-(1-radius x y)),
      max_eq_right (by linarith : 0 ≤ y-(1+radius x y)),
      min_eq_right (by linarith : 1000*(x-(1-radius x y)) ≤ 1),
      min_eq_right (by linarith : 1000*(y-(1+radius x y)) ≤ 1)]
  unfold radius
  ring

theorem apart {x y h s t : ℝ} (p : inside x y) (strict : h < radius x y)
    (hs : |s-1| ≤ h) (ht : |t-1| ≤ h) : keep 1000 t y < keep 1000 s x := by
  have u := (ppm p).2
  obtain ⟨a,b,c,d⟩ := p
  obtain ⟨e,f⟩ := abs_le.mp hs
  obtain ⟨j,k⟩ := abs_le.mp ht
  unfold keep release
  rw [max_eq_right (by linarith : 0 ≤ y-t),min_eq_right (by linarith : 1000*(y-t) ≤ 1)]
  have r := min_le_right (1:ℝ) (1000*max 0 (x-s))
  unfold radius at strict
  rcases le_total 0 (x-s) with z|z
  · rw [max_eq_right z] at r ⊢
    linarith
  · rw [max_eq_left z] at r ⊢
    linarith

def last (s : ℝ) (i : ℕ) := if i = 248 then s else 1
theorem initial (s f : ℝ) (i : ℕ) (e : i ≤ 248) :
    states 1000 f (last s) i = states 1000 f flat i := by
  induction i with
  | zero => simp [states,trace]
  | succ i ih =>
    have v : last s i = flat i := by simp [last,flat,show i ≠ 248 by omega]
    rw [next,next,v,input,input,ih (by omega)]

theorem final_step (s f : ℝ) :
    states 1000 f (last s) 249 = keep 1000 s (input 1000 f flat 248) := by
  rw [next,input,input,initial s f 248 le_rfl,show last s 248 = s by simp [last]]
  norm_num

theorem possible {x y : ℝ} (p : inside x y) (h : ℝ) :
    (∃ s t, |s-1| ≤ h ∧ |t-1| ≤ h ∧ keep 1000 s x = keep 1000 t y) ↔
    radius x y ≤ h := by
  constructor
  · rintro ⟨s,t,l,r,v⟩
    exact le_of_not_gt (fun bad => (apart p bad l r).ne v.symm)
  · intro ge
    have pos : 0 ≤ radius x y := by linarith [(ppm p).1]
    refine ⟨1-radius x y,1+radius x y,?_,?_,touch p⟩
    · rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg pos]; exact ge
    · rw [add_sub_cancel_left,abs_of_nonneg pos]; exact ge

/-- At this tolerance some two histories are indistinguishable at the
    outlet. Below it, independent perturbations on just the last pulse
    cannot make the levels equal. This tests exact overlap, not price. -/
theorem collision_iff (h : ℝ) :
    (∃ s t, |s-1| ≤ h ∧ |t-1| ≤ h ∧
      states 1000 a (last s) 249 = states 1000 b (last t) 249) ↔
    radius x₀ y₀ ≤ h := by
  simp only [final_step]
  exact possible (x:=x₀) (y:=y₀) incoming h

end Hide

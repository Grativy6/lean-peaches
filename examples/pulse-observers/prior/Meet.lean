import Flow

/- Exact endpoints with the earlier one-ppb onset uncertainty. The two
   possible histories may have different ripple and onset sequences. -/
noncomputable section
namespace Meet
open Travel Leaky Drain Edges Flow Wake

def feasible (f : ℝ) (t z : ℕ → ℝ) :=
  ∀ i, i < 17 → 0 ≤ waste f t z i ∧ 0 ≤ Wake.level f t z (i+1)

def output (m d f x : ℝ) :=
  ∃ t z, permitted t ∧ band m d z ∧ feasible f t z ∧ Wake.level f t z 17 = x

def lower (m d : ℝ) := left + up m * d
def upper (m d : ℝ) := right - down m * d
def collision (m d : ℝ) := ∃ x, output m d b x ∧ output m d a x
def radius (m : ℝ) := (right-left)/(up m+down m)

theorem endpoint {m d : ℝ} (hm : allowed m) (hd : small d) :
    output m d b (lower m d) ∧ output m d a (upper m d) := by
  obtain ⟨⟨z,hz,eqz⟩,⟨w,hw,eqw⟩⟩ := reach hm hd.1
  obtain ⟨t,ht,x⟩ := attained (f:=b) (Or.inr rfl) 17 le_rfl true
  obtain ⟨v,hv,y⟩ := attained (f:=a) (Or.inl rfl) 17 le_rfl false
  have zsafe := guard_band hm hd hz
  have wsafe := guard_band hm hd hw
  have fb : source b := Or.inr rfl
  have fa : source a := Or.inl rfl
  refine ⟨⟨t,z,ht,hz,fun _ i => (stable ht zsafe fb i).2,?_⟩,
          ⟨v,w,hv,hw,fun _ i => (stable hv wsafe fa i).2,?_⟩⟩
  · rw [add_shift ht zsafe fb 17 le_rfl,eqz,x];rfl
  · rw [add_shift hv wsafe fa 17 le_rfl,eqw,y,upper,sub_eq_add_neg];rfl

theorem nearest {m d x y : ℝ} (hm : allowed m) (hd : small d)
    (hx : output m d b x) (hy : output m d a y) : x ≤ lower m d ∧ upper m d ≤ y := by
  obtain ⟨t,z,ht,hz,_,rfl⟩ := hx
  obtain ⟨v,w,hv,hw,_,rfl⟩ := hy
  rw [add_shift ht (guard_band hm hd hz) (Or.inr rfl) 17 le_rfl,
      add_shift hv (guard_band hm hd hw) (Or.inl rfl) 17 le_rfl,lower,upper,sub_eq_add_neg]
  exact ⟨add_le_add (encloses ht (Or.inr rfl) 17 le_rfl).2 (bounds hz).2,
    add_le_add (encloses hv (Or.inl rfl) 17 le_rfl).1 (bounds hw).1⟩

theorem mono {m d e f x : ℝ} (hm : allowed m) (le : d ≤ e)
    (hx : output m d f x) : output m e f x := by
  obtain ⟨t,z,ht,hz,k,rfl⟩ := hx
  exact ⟨t,z,ht,fun i => ⟨(neg_le_neg (mul_le_mul_of_nonneg_left le hm.1)).trans
    (hz i).1,(hz i).2.trans le⟩,k,rfl⟩

theorem range_ok {m : ℝ} (hm : allowed m) : small (radius m) := by
  have pos := add_pos (Flow.pos hm).1 (Flow.pos hm).2
  have gap := sub_pos.mpr (spans.1.trans spans.2)
  refine ⟨(div_pos gap pos).le,(div_le_iff₀ pos).mpr ?_⟩
  obtain ⟨p,q,r,s,j,k⟩ := sizes
  obtain ⟨l,u,v,w⟩ := Price.levels
  unfold up down
  linarith [mul_nonneg hm.1 (show 0 ≤ N by linarith),mul_nonneg hm.1 (show 0 ≤ P by linarith)]

theorem distinct {m d : ℝ} (hm : allowed m) :
    lower m d < upper m d ↔ d < radius m := by
  rw [lower,upper,radius,lt_div_iff₀ (add_pos (Flow.pos hm).1 (Flow.pos hm).2)]
  constructor <;> intro p <;> linarith

theorem touch {m : ℝ} (hm : allowed m) : collision m (radius m) := by
  have h := div_mul_cancel₀ (right-left) (add_pos (Flow.pos hm).1 (Flow.pos hm).2).ne'
  have eq : upper m (radius m) = lower m (radius m) := by
    unfold upper lower radius
    linarith only [h]
  obtain ⟨x,y⟩ := endpoint hm (range_ok hm)
  exact ⟨_,x,eq ▸ y⟩

/-- No restriction on the requested tolerance. At and above the first
    collision the smaller witness remains legal. -/
theorem exact_tie {m d : ℝ} (hm : allowed m) (hd : 0 ≤ d) :
    collision m d ↔ radius m ≤ d := by
  constructor
  · rintro ⟨x,l,r⟩
    by_contra! before
    have h := nearest hm ⟨hd,before.le.trans (range_ok hm).2⟩ l r
    exact (not_lt_of_ge (h.2.trans h.1)) ((distinct hm).mpr before)
  · intro after
    obtain ⟨x,l,r⟩ := touch hm
    exact ⟨x,mono hm after l,mono hm after r⟩

theorem double : radius 0 = 2 * radius 1 := by
  unfold radius up down
  rw [show P + 1*N + (N + 1*P) = 2*(P + 0*N + (N + 0*P)) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Meet

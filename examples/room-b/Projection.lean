import Ends

/- When a change is sampled at a common conditional rate within a
   displayed cell, the observed tables identify that rate wherever
   the cell has mass. A hold transports the entire old fibre and
   no other fibre to the same reading. No equiprobability is assumed. -/
noncomputable section
namespace Projection
open GapWord Masks Finset Pattern Flow Hidden
variable {μ : Tree} {w : Rates} {n : ℕ}

/-- Uniform conditional action inside each cell at one observation. -/
def localAt (μ : Tree) (n : ℕ) :=
  ∀ u : Word, u.length=n → ∃ z : ℝ, ∀ v : Word, v.length=n → clocks v=clocks u →
    μ (true::v)=z * μ v

theorem identify (h : Shows μ w) (a : Law w) (u : Word) (z : ℝ)
    (rule : ∀ v : Word, v.length=u.length → clocks v=clocks u → μ (true::v)=z * μ v) :
    weight w (true::u)=z * weight w u := by
  let n := u.length
  let r := GapWord.last u
  let f := changes u
  have l : r≤n := in_range u
  have sum : (∑ v ∈ fibre (n+1) r f, μ v) =
      (1-z)*(∑ v ∈ fibre n r f, μ v) := by
    rw [holding n r f l,sum_image (injective false).injOn,mul_sum]
    refine sum_congr rfl fun v t => ?_
    obtain ⟨i,j,k⟩ := (member _ _ _ _).mp t
    have common := rule v i (Prod.ext j k)
    linarith only [common,h.fork v]
  have memberU : u ∈ fibre n r f := (member _ _ _ _).mpr ⟨rfl,rfl,rfl⟩
  have positive : 0 < (ways r f : ℝ) := by
    rw [← number n r f l]
    exact_mod_cast card_pos.mpr ⟨_,memberU⟩
  rw [h.totals _ _ _ (l.trans (Nat.le_succ n)),h.totals _ _ _ l,cell,cell,
    mul_left_comm (1-z)] at sum
  have wHeld := mul_left_cancel₀ positive.ne' sum
  change w (n+1) (n+1) = z * w n r
  linarith only [wHeld,Flow.split a n r l]

theorem propagate (h : Shows μ w) (a : Law w) (p : Word) (good : localAt μ p.length)
    (x : ℝ) (e : μ p=x*weight w p) (d : Bool) :
    μ (d::p)=x*weight w (d::p) := by
  obtain ⟨z,g⟩ := good p rfl
  have changeStep : μ (true::p)=x*weight w (true::p) := by
    rw [g p rfl rfl,e,identify h a p z g,mul_left_comm]
  cases d
  · have t := congrArg (x*·) (cylinder a p)
    linarith only [t,h.fork p,e,changeStep]
  exact changeStep

/-- The three stationary possibilities are unchanged if the
    per-history masses are free and the same action is required
    whenever the two readings recur. -/
theorem stationary (h : Shows μ w) (a : Law w)
    (policy : ∃ f : ℕ × ℕ → ℝ, ∀ u : Word, μ (true::u)=f (clocks u) * μ u) :
    Stationary.byClocks w := by
  obtain ⟨f,g⟩ := policy
  refine ⟨f,fun u => identify h a u _ ?_⟩
  intro v _ e
  rw [g,e]

end Projection

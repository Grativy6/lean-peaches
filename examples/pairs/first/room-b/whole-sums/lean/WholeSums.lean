import FourSwitches
open Finset Orchard Stripes.Slide Filter Topology
open scoped Classical
noncomputable section

namespace WholeSums

def eqN (a b : Nat) := a = b
def neN (a b : Nat) := a ≠ b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def allMap (f : (Nat → Nat) → Prop) := ∀ p, f p
def plusN (a b : Nat) := a+b
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def calibrated (f : Reading) := f=deficit
def sparseInput := cover
def everyPattern (f : Reading) :=
  ∀ s : Finset Nat, Tendsto (fun N : Nat =>
    (((range N).filter (fun r => ∀ b∈s, f (b+2^r)=f b)).card:ℝ)/N) atTop (𝓝 1)
def margin := thin
def priceFits (f : Reading) (b m w c : Nat) :=
  ∃ fail : Finset Nat, fail.card≤c ∧ accepts f b m w fail
def freeBits (f : Reading) (b m w c : Nat) :=
  ∃ keys : Finset Nat, keys⊆range w ∧ w≤keys.card+c ∧ good f b m keys
def sharp (w c : Nat) :=
  ∃ fail : Finset Nat, fail.card=c ∧ (∀ i∈fail, i<2^w) ∧
    ∀ keys : Finset Nat, keys⊆range w →
      (∀ s⊆keys, value s∉fail) → keys.card+c≤w
def streak (f : Reading) (b m w L : Nat) :=
  ∃ i, m ≤ i ∧ i+L≤m+w ∧ block f b i L
def after (f : Reading) (b m L : Nat) := ∃ i, m ≤ i ∧ block f b i L
def together (f : Reading) (b : Nat) := ∃ T, thick T ∧ unrestricted f b T
def bounded (g : Reading) := ∀ n, g n≤n
def missing (g : Reading) (n : Nat) := n-g n
def measured (t v : Nat) := estimate (16+2*t)=some v
def same := actual

def OriginalLaw : Prop :=
allMap (fun f => implies (calibrated f) (everyPattern f))

def UniformLaw : Prop :=
allMap (fun f => implies (sparseInput f) (allN (fun b => allN (fun q => margin f b q))))

def FreeLaw : Prop :=
allMap (fun f => allN (fun b => allN (fun m => allN (fun w => allN (fun c =>
  implies (priceFits f b m w c) (freeBits f b m w c))))))

def SharpLaw : Prop :=
allN (fun w => allN (fun c => implies (leN c w) (sharp w c)))

def RunLaw : Prop :=
allMap (fun f => allN (fun b => allN (fun m => allN (fun w => allN (fun c =>
  allN (fun k => implies (priceFits f b m w c)
  (implies (leN (timesN (nextN c) k) w) (streak f b m w k))))))))

def LongerLaw : Prop :=
allMap (fun f => implies (sparseInput f)
  (allN (fun b => allN (fun m => allN (fun k => after f b m k)))))

def InfiniteLaw : Prop :=
allMap (fun f => implies (sparseInput f) (allN (fun b => together f b)))

def RootsLaw : Prop :=
allMap (fun g => implies (bounded g) (allN (fun b => allN (fun u =>
 iffP (eqN (missing g (plusN b u)) (missing g b))
      (eqN (g (plusN b u)) (plusN (g b) u))))))

def CountLaw : Prop :=
allN (fun t => implies (ltN t 16)
 (both (implies (ltN t 15) (measured t 0)) (implies (eqN t 15) (measured t 2))))

def SwitchLaw : Prop :=
allN (fun t => implies (ltN t 16) (iffP (same t) (neN t 15)))

theorem original_law : OriginalLaw := by
  intro f h
  change f=deficit at h
  subst f
  intro s
  apply (Stripes.Slide.density_one s).congr'
  filter_upwards with N
  have eq : copies s N = (range N).filter (fun r => ∀ b∈s, deficit (b+2^r)=deficit b) := by
    ext i
    rw [copies,mem_filter,mem_filter]
    rfl
  rw [eq]

theorem uniform_law : UniformLaw := by
  intro _ h b q
  exact Orchard.uniform h b q

theorem free_law : FreeLaw := by
  intro f b m w c h
  obtain ⟨_,p,z⟩ := h
  obtain ⟨s,r,k,o⟩ := Orchard.simultaneous z
  exact ⟨s,r,k.trans (Nat.add_le_add_left p _),o⟩

theorem sharp_law : SharpLaw := by
  intro _ _ h
  exact Orchard.optimal h

theorem run_law : RunLaw := by
  intro f b m w c k h fit
  obtain ⟨_,p,z⟩ := h
  exact Orchard.stretch z ((Nat.mul_le_mul_right k (Nat.add_le_add_right p 1)).trans fit)

theorem longer_law : LongerLaw := by
  intro f h
  exact Orchard.fresh h

theorem infinite_law : InfiniteLaw := by
  intro f h
  exact Orchard.infinite_choices h

theorem roots_law : RootsLaw := by
  intro g h b u
  have x := h (b+u)
  have y := h b
  unfold iffP eqN missing plusN
  omega

theorem count_law : CountLaw := by
  intro t m
  have h := Orchard.counts t m
  unfold both implies eqN ltN measured
  split_ifs at h <;> constructor <;> intro p <;> first | exact h | omega

theorem switch_law : SwitchLaw := by
  exact Orchard.four

end WholeSums

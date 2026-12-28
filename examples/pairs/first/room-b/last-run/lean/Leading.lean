import FirstFour
import AtHundred

namespace Lead
open Window.K Window.Warning Window.Exponents Window.Hundred

def readAll (n : ℕ) :=
  if n≤16 then label n else if n=33 then label 32 else read n

def labels := (List.range 33).filter (fun r => decide (r≤16 ∨ r=32))
def decode (code : ℕ × ℕ) := labels.find? (fun a => decide (label a=code))

theorem chart {r : ℕ} (valid : old r) : decode (label r)=some r := by
  have check : ∀ i : Fin 33, (i.val≤16 ∨ i.val=32) →
      decode (label i.val) = some i.val := by decide +kernel
  unfold old at valid
  exact check ⟨r,by omega⟩ valid

theorem sound {n b : ℕ} (power : ways n 16=2^b) : readAll n = label b := by
  unfold readAll
  split
  · next yes =>
      have eq := (saturated n 16 yes).symm.trans power
      rw [Nat.pow_right_injective (by decide : 2≤2) eq]
  split
  · next yes =>
      subst n
      have eq := (odd_half 16).1.symm.trans power
      rw [show b=32 from (Nat.pow_right_injective (by decide : 2≤2) eq).symm]
  · next no =>
      exact read_label ((power_iff _ _).mpr ⟨by omega,b,power⟩) no power

theorem transfer {n b m : ℕ} (pow : ways n 16=2^b) (ok : Tight m) (div : 48∣m) :
    decode (readAll n)=some (b%m) := by
  rw [sound pow,project div]
  exact chart (Window.Exponents.actual ok pow)

theorem three {n b : ℕ} (pow : ways n 16=2^b) :
    decode (readAll n)=some (b%720720) ∧
    decode (readAll n)=some (b%144403552893600) ∧
    decode (readAll n)=some (b%69720375229712477164533808935312303556800) :=
  ⟨transfer pow Window.Exponents.anchor (by decide),transfer pow Window.Exponents.stage8 (by decide),
    transfer pow Window.Hundred.proved (by decide)⟩

/-- Conditional case label. All thirteen cases in the middle group have
    the same length clue. The label count asks for no actual later hit. -/
def enough (w : ℕ) :=
  ∃ f : ℕ → ℕ, (∀ i, old i → f i < 2^w) ∧
    ∀ i j, old i → old j → lift i%3=lift j%3 → f i=f j → i=j

theorem cost (w : ℕ) : enough w ↔ 4≤w := by
  constructor
  · rintro ⟨f,paid,inj⟩
    have count : 13≤2^w := by
      let g : Fin 13 → Fin (2^w) := fun i => ⟨f (i.val+4),paid _ (by unfold old;omega)⟩
      have faithful : Function.Injective g := by
        intro i j eq
        have h : f (i.val+4)=f (j.val+4) := congrArg Fin.val eq
        have := inj _ _ (by unfold old;omega : old (i.val+4)) (by unfold old;omega : old (j.val+4))
          (by unfold lift;omega) h
        exact Fin.ext (by omega)
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g faithful
    by_contra! low
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w≤3)
    omega
  · intro wide
    refine ⟨fun i => taps (high (i%16)),?_,?_⟩
    · intro i _
      have := Nat.pow_le_pow_right (by decide : 0<2) wide
      change taps (high (i%16)) < 2^w
      unfold taps
      omega
    · intro i j p q a h
      exact identify p q (Prod.ext a h)

end Lead

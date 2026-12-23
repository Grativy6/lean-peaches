import SameIndex
noncomputable section
namespace Window.Three
open Window.K Window.Warning Window.Exponents Window.Prefix Finset

open Window.Hundred
set_option exponentiation.threshold 32768
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
variable {k Q m N d j i q a b t r L x y : ℕ}
variable {S : Finset ℕ}

/-- The comparison remembers the label and the largest prime allowed.
    Earlier tests return only pass or fail. -/
def remaining (Q : ℕ) : Finset ℕ :=
  if Q<163 then {10441,2387,10178}
  else if Q<1621 then {10441,10178}
  else if Q<11503 then {10441}
  else ∅

theorem reading_set : target Q extra y ↔ y∈remaining Q := by
  rw [history_price]
  unfold remaining
  split_ifs <;> simp <;> omega

def transmits (Q w : ℕ) :=
  ∃ (save : ℕ → Fin (2^w)) (load : Fin (2^w) → ℕ),
    ∀ y, target Q extra y → load (save y)=y

theorem message_size {w : ℕ} : transmits Q w ↔ width (remaining Q).card ≤ w := by
  classical
  rw [width_iff]
  constructor
  · rintro ⟨save,load,correct⟩
    let e : ↥(remaining Q) → Fin (2^w) := fun y => save y.val
    have inj : Function.Injective e := by
      intro x y eq
      apply Subtype.ext
      exact (correct _ (reading_set.mpr x.property)).symm.trans
        ((congrArg load eq).trans (correct _ (reading_set.mpr y.property)))
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective e inj
  intro enough
  have lim : Fintype.card ↥(remaining Q) ≤ Fintype.card (Fin (2^w)) := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using enough
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le lim
  let save : ℕ → Fin (2^w) := fun y =>
    if h : y∈remaining Q then e ⟨y,h⟩ else ⟨0,Nat.two_pow_pos _⟩
  have hits : ∀ y, target Q extra y → ∃ x, target Q extra x ∧ save x=save y :=
    fun y h => ⟨y,h,rfl⟩
  let load : Fin (2^w) → ℕ := fun i =>
    if h : ∃ x, target Q extra x ∧ save x=i then Classical.choose h else 0
  refine ⟨save,load,?_⟩
  intro y h
  rw [show load (save y) = Classical.choose (hits y h) from dite_eq_left (hits y h)]
  obtain ⟨hx,eq⟩ := Classical.choose_spec (hits y h)
  have unique : ∀ x y, target Q extra x → target Q extra y → save x=save y → x=y := by
    intro x z u v r
    unfold save at r
    rw [dite_eq_left (reading_set.mp u),dite_eq_left (reading_set.mp v)] at r
    exact congrArg Subtype.val (e.injective r)
  exact unique _ _ hx h eq

theorem exact_bits (still : Q<11503) {w : ℕ} :
    transmits Q w ↔ (if Q<163 then 2 else if Q<1621 then 1 else 0)≤w := by
  rw [message_size]
  unfold remaining
  split_ifs <;> first | omega | exact Iff.rfl

theorem no_record (done : 11503≤Q) : ¬target Q extra y := by rw [history_price];omega

/-- All possible readings fail, even when the cost of identifying one is positive. -/
theorem no_message_needed (h : target Q extra y) (n : ℕ) :
    ways n 16%11503 ≠ y := by
  obtain ⟨_,b,_,same,rfl⟩ := h
  exact no_continuation same n

theorem minimal_cycle : IsLeast {t : ℕ | 0<t ∧
    ∀ b, 2^(b+t*nextPeriod)%11503=2^b%11503} 3 := by
  constructor
  · refine ⟨by decide,fun b => ?_⟩
    have ret : 2^(nextPeriod*3) ≡ 1 [MOD 11503] :=
      enlarge split_period.2.2.1 safe11503.loop
    rw [Nat.mul_comm 3]
    exact roll ret (Nat.add_modEq_left_iff.mpr (dvd_refl _))
  rintro t ⟨pos,same⟩
  by_contra! h
  have av (j : ℕ) : 2^(extra+j*nextPeriod)%11503=value card11503 extra j := by
    rw [Nat.mul_comm j];exact shift safe11503.loop _
  have eq := same extra
  rw [av,show 2^extra%11503=value card11503 extra 0 by
    simpa only [Nat.zero_mul,add_zero] using av 0] at eq
  rcases (by omega : t=1 ∨ t=2) with rfl|rfl
  · exact (by decide +kernel : value card11503 extra 1≠value card11503 extra 0) eq
  exact (by decide +kernel : value card11503 extra 2≠value card11503 extra 0) eq

end Window.Three

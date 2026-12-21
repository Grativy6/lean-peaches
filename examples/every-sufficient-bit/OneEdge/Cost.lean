import OneEdge.Hidden

/-! A counting lower bound on a common message. The quantifier order in
Fits lets the encoder see the graph, but all its observers get the same bits. -/
namespace OneEdge
open SimpleGraph Branch Branch.Role

theorem linearLower (k t b : ℕ) (fits : Fits (W k t) 1 b) : k ≤ b := by
  obtain ⟨decode,ok⟩ := fits
  have enc (s : Bits k) : ∃ msg : Bits b, ∀ o,
      decode o (readAt (net t s) o 1) msg ↔ o ∈ X (net t s) :=
    ok _ (Branch.connected t s) (by rw [Branch.size]; omega) (maxBound t s)
  choose code correct using enc
  have inj : Function.Injective code := by
    intro s q h
    funext i
    have hs := correct s (arm i observer)
    have hq := correct q (arm i observer)
    rw [sameReading, membership, h] at hs
    rw [sameReading, membership] at hq
    have eq := hs.symm.trans hq
    cases a : s i <;> cases c : q i <;> first | rfl | simp [a,c] at eq
  have hc := Fintype.card_le_of_injective code inj
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

/-- At every order n ≥ 9, a label set of that size requires at least
floor((n-4)/5) shared bits at radius one. Sending n bits always works. -/
theorem radiusOne (n : ℕ) (hn : 9 ≤ n) :
    ∃ k t : ℕ, Fintype.card (W k t) = n ∧ Fits (W k t) 1 n ∧
    ∀ b, Fits (W k t) 1 b → (n-4)/5 ≤ b := by
  let k := (n-4)/5
  let t := (n-4)%5
  have sz : Fintype.card (W k t) = n := by
    rw [Branch.size]
    unfold k t
    omega
  exact ⟨k,t,sz,sz ▸ tableBits (W k t) 1,linearLower k t⟩

/-- For every fixed radius at least two, one bit works for all label sets,
and zero bits fail on at least one label set. -/
theorem exactOneBit (R : ℕ) (hR : 2 ≤ R) :
    (∀ (β : Type) [Fintype β] [DecidableEq β], Fits β R 1) ∧
    (∃ r : ℕ, ¬ Fits (V r) R 0) :=
  ⟨fun β _ _ => oneBit β hR,zeroFails R⟩

/-- Allow a decoder for each finite label type of a given order. -/
def WorksAt (n R b : ℕ) : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β], Fintype.card β = n → Fits β R b

/-- The message cost at radius one is bounded above and below by linear
functions of the number of vertices. -/
theorem radiusOneCost (n : ℕ) (hn : 9 ≤ n) :
    WorksAt n 1 n ∧ ∀ b, WorksAt n 1 b → (n-4)/5 ≤ b := by
  constructor
  · intro β _ _ e
    rw [← e]
    exact tableBits β 1
  · intro b hb
    obtain ⟨k,t,sz,_,low⟩ := radiusOne n hn
    exact low b (hb _ sz)

end OneEdge

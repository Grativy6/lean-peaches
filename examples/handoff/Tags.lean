import Question

/-!
# One shared error budget

The eight ordinary distances are unchanged. A fixed number of separately
transmitted bits may be appended. At most one distance OR one bit may
change. The packet structure and the two question definitions are shared.
-/

noncomputable section
open HiddenSimplex
open GeometricParity (Table edges)
open EightReadings (Packet Near)

namespace WhichQuestion
variable {n : ℕ} {A : Type}

abbrev Bits (n : ℕ) := Fin n → Bool

def OneFlip (t u : Bits n) : Prop :=
  ∀ i j, t i ≠ u i → t j ≠ u j → i = j

def Arrives (u : Packet) (tag : Bits n) (v : Packet) (seen : Bits n) : Prop :=
  (seen = tag ∧ Near v u) ∨ (v = u ∧ OneFlip seen tag)

/-- The lower bounds allow arbitrary fixed-length binary annotations,
including ones depending on the geometry and on the original readings. -/
def Enough (z : Fin 4 → ℤ) (n : ℕ) (target : Bool → Table → Packet → A) : Prop :=
  ∃ (write : Bool → Table → Packet → Bits n) (read : Bits n → Packet → A),
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (b : Bool) (p : Mark 4 → E) (v : Packet) (seen : Bits n),
      Arrives (original z b p) (write b (edges p) (original z b p)) v seen →
      read seen v = target b (edges p) (original z b p)

noncomputable def geometry : Bool → Table → Packet → Table := fun _ x _ => x
noncomputable def numbers : Bool → Table → Packet → Packet := fun _ _ u => u
noncomputable def source : Bool → Table → Packet → Bool := fun b _ _ => b

/-- A vulnerable bit suffices for every within-report distance. If that
bit flipped, the entire measurement packet arrived intact, and the two
protocols agree on their first seven slots. -/
theorem geometry_one (z : Fin 4 → ℤ) : Enough z 1 geometry := by
  refine ⟨fun b _ _ _ => b, fun t v => interpret z (t 0) v, ?_⟩
  intro E _ _ b p v seen h
  rcases h with ⟨rfl,hv⟩ | ⟨rfl,_⟩
  · exact interpret_correct z b p v hv
  · exact interpret_correct z (seen 0) p _ (cross_near z b (seen 0) p)

/-- Two equal tags select the decoder. A split tag spends the only fault
on a bit. In that branch the exact original numbers are already present. -/
noncomputable def keep (z : Fin 4 → ℤ) (t : Bits 2) (v : Packet) : Packet :=
  if t 0 = t 1 then restorePacket z (t 0) v else v

theorem numbers_two (z : Fin 4 → ℤ) : Enough z 2 numbers := by
  refine ⟨fun b _ _ _ => b, keep z, ?_⟩
  intro E _ _ b p v seen h
  rcases h with ⟨rfl,hv⟩ | ⟨rfl,ht⟩
  · simpa only [keep, if_true, numbers] using (protected_bit z b p v hv).1
  · change keep z seen (original z b p) = original z b p
    rw [keep]
    split_ifs with eq
    · have h0 : seen 0 = b := by
        by_contra ne
        exact (show (0:Fin 2) ≠ 1 by decide) (ht 0 1 ne (eq ▸ ne))
      rw [h0]
      exact (cross_decode z b b p).1
    · rfl

noncomputable def majority (t : Bits 3) : Bool := if t 0 = t 1 then t 0 else t 2

theorem majority_correct (t : Bits 3) (b : Bool) (h : OneFlip t (fun _ => b)) :
    majority t = b := by
  rw [majority]
  split_ifs with eq
  · by_contra ne
    exact (show (0:Fin 3) ≠ 1 by decide) (h 0 1 ne (eq ▸ ne))
  · by_contra ne
    have a : t 0 = b := by
      by_contra x
      exact (show (0:Fin 3) ≠ 2 by decide) (h 0 2 x ne)
    have c : t 1 = b := by
      by_contra x
      exact (show (1:Fin 3) ≠ 2 by decide) (h 1 2 x ne)
    exact eq (a.trans c.symm)

/-- After fixing the selector, use either earlier decoder. Comparing
the resulting payload and three bits with the received values locates
the substitution, including a substitution in a check or the tag. -/
theorem everything_three (z : Fin 4 → ℤ) (target : Bool → Table → Packet → A) :
    Enough z 3 target := by
  refine ⟨fun b _ _ _ => b, fun t v =>
    target (majority t) (interpret z (majority t) v) (restorePacket z (majority t) v), ?_⟩
  intro E _ _ b p v seen h
  have hb : majority seen = b := by
    rcases h with ⟨rfl,_⟩ | ⟨_,ht⟩
    · simp [majority]
    · exact majority_correct seen b ht
  have hv : Near v (original z b p) := by
    rcases h with ⟨_,hv⟩ | ⟨rfl,_⟩
    · exact hv
    · exact fun _ _ bad => (bad rfl).elim
  dsimp only
  rw [hb, interpret_correct z b p v hv, (protected_bit z b p v hv).1]

/-- Two different messages at most two bits long always have a common
one-flip delivery. Take the first bit from a and the rest from b. -/
theorem overlap (hn : n ≤ 2) (a b : Bits n) :
    ∃ t, OneFlip t a ∧ OneFlip t b := by
  let t : Bits n := fun i => if i.val = 0 then a i else b i
  refine ⟨t,?_,?_⟩
  · intro i j hi hj
    have u : i.val ≠ 0 := fun e => hi (if_pos e)
    have v : j.val ≠ 0 := fun e => hj (if_pos e)
    exact Fin.ext (by omega)
  · intro i j hi hj
    have u : i.val = 0 := Classical.byContradiction fun e => hi (if_neg e)
    have v : j.val = 0 := Classical.byContradiction fun e => hj (if_neg e)
    exact Fin.ext (u.trans v.symm)

end WhichQuestion

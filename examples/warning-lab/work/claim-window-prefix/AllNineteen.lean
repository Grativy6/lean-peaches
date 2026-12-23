import FourCutoffs
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

open Window.Hundred
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 32768
variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}

/-- The low digits of an already possible exponent can recur arbitrarily late.
    Use every q-1 and the target period as simultaneous divisors of an offset. -/
theorem later_copy (hk : 2≤k) (pm : 0<m) (pass : Reaches Q k m a) :
    Returns Q k m a := by
  obtain ⟨x,c,h,e⟩ := pass
  let W := ∏ q∈primes Q k, (q-1)
  have pos : 0<W := prod_pos fun _ g => Nat.sub_pos_of_lt (prime_key.mp g).1.one_lt
  intro L
  let t := m*W*(L+1)
  have big : L+1≤t := Nat.le_mul_of_pos_left _ (Nat.mul_pos pm pos)
  have mod : c+t ≡ c [MOD m] :=
    Nat.add_modEq_left_iff.mpr ((dvd_mul_right m W).trans (dvd_mul_right _ _))
  have repl : Fits Q k x (c+t) := by
    intro q g lo hi
    have inSet := prime_key.mpr ⟨g,lo,hi⟩
    have dv : q-1 ∣ W := dvd_prod_of_mem (fun q => q-1) inSet
    have w : c+t ≡ c [MOD q-1] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dv m) _)
    exact (h g lo hi).trans (roll (fermat g (by omega)) w).symm
  obtain ⟨n,lt,y⟩ := (common_row hk).mp (row_exists repl) L
  exact ⟨n,_,lt,by omega,y,(show (c+t)%m=c%m from mod).trans e⟩

theorem old_rows (big : 32<m) (e : original a) : Reaches Q 16 m a := by
  have h : a<m := by unfold original at e; omega
  exact ⟨_,a,actual_fits Q (small_power e),Nat.mod_eq_of_lt h⟩

theorem eighteen (big : 32<m) (h : Forces Q m) :
    Returns Q 16 m a ↔ original a := by
  constructor
  · intro w
    obtain ⟨n,b,g,e⟩ := real_label w
    exact e ▸ h g
  exact fun v => later_copy (by decide) (by omega) (old_rows big v)

def nineteen (Q m special : ℕ) :=
  ∀ a, Returns Q 16 m a ↔ original a ∨ a=special

theorem all_labels (big : 32<m) (extra : Returns Q 16 m z)
    (only : ∀ ⦃n b⦄, Fits Q 16 n b → original (b%m) ∨ b%m=z) :
    nineteen Q m z := by
  intro a
  constructor
  · intro w
    obtain ⟨n,b,g,e⟩ := real_label w
    exact e ▸ only g
  rintro (v|rfl)
  · exact later_copy (by decide) (by omega) (old_rows big v)
  exact extra

theorem list97 : nineteen 12610 M97 gap97 :=
  all_labels (by decide) missing97 fun _ _ h => left97 h (at96 (fits_mono h (by decide)))

theorem list103 : nineteen 15450 M103 gap103 :=
  all_labels (by decide) missing103 fun _ _ h => left103 h (full101 (fits_mono h (by decide)))

theorem list107 : nineteen 17976 M107 gap107 :=
  all_labels (by decide) missing107 fun _ _ h => left107 h (full103 (fits_mono h (by decide)))

def shared : ℕ := 1016336191492922089800523771490016466281612

theorem only14 :
    ∀ j ∈ List.range 101, allSee family101 (gap97+M97*j)=true → j=14 := by
  decide +kernel

theorem across (h : Fits 12610 16 n b) (endOld : b%M97=gap97) :
    b%M101=shared := by
  let v := b%M101
  have low : v%M97=gap97 := by
    rw [show v%M97=b%M97 from Nat.mod_mod_of_dvd b (by decide : M97∣M101)]
    exact endOld
  have small : v<M101 := Nat.mod_lt _ (by decide)
  have room : v/M97<101 := (Nat.div_lt_iff_lt_mul (by decide : 0<M97)).mpr
    (by rw [show 101*M97=M101 by decide];exact small)
  have yes : allSee family101 v=true :=
    panels legal101 (by decide +kernel) (by decide +kernel) h
  have z := Nat.mod_add_div v M97
  rw [low] at z
  have j := only14 _ (List.mem_range.mpr room) (by rw [z];exact yes)
  rw [j] at z
  exact z.symm.trans (by decide : gap97+M97*14=shared)

theorem list101 : nineteen 12610 M101 shared := by
  have newRow : Returns 12610 16 M101 shared := by
    intro L
    obtain ⟨n,b,u,v,w,h⟩ := missing97 L
    exact ⟨n,b,u,v,w,across w.1 h⟩
  refine all_labels (by decide) newRow ?_
  intro n b h
  rcases left97 h (at96 (fits_mono h (by decide))) with good|other
  · exact .inl (more101 (fits_mono h (by decide)) good)
  exact .inr (across h other)

theorem different101 : shared ≠ gap101 ∧ shared%M97=gap97 ∧
    shared/M97=14 ∧ shared%(M101/97)=12 ∧ ¬original shared := by
  unfold original;decide +kernel

end Window.Prefix

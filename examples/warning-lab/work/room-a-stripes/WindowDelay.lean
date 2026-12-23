import SingleStream

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {M E h : ℕ}

theorem starts_late (p : Prefix A a n) (_bit : r < 2)
    (c : Choice A (start a r) (rate a r) x C D W) (s : Stops A x E) (past : onset a ≤ n) :
    n < E := ((early_order p c s).1).mpr past

theorem stream_zero (p : Prefix A a n) (bit : r < 2)
    (c : Choice A (start a r) (rate a r) x C D W) (s : Stops A x E) (past : onset a ≤ n)
    (later : n+14 ≤ M) (last : Readable a r M y) (width : q ≤ 14) :
    n+q < E ↔ (y/2^n+shift a r)%2^q=0 := by
  simpa only [block,Nat.mod_add_mod] using
    zero_test p bit (read_choice p bit c) s (starts_late p bit c s past) later last width

/-- A match through h−1 digits and a failure at the next one.
    Here i is the starting index in the chosen block, counting from 0. -/
abbrev IsDelay (v T i h : ℕ) :=
  1 ≤ h ∧ (v/2^i+T)%2^(h-1)=0 ∧ (v/2^i+T)%2^h≠0

theorem reduce_block (z n i T j L : ℕ) (le : i+j ≤ L) :
    (z/2^(n+i)+T)%2^j = (block z n L/2^i+T)%2^j := by
  have same : block z n L%2^(i+j) = z/2^n%2^(i+j) :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ le)
  have low := Deep.trim (Nat.le_add_right i j) same
  have next := (Stripes.Continue.digit_agree low j).mp same
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.add_mod,Nat.add_mod (block _ _ _ / _),next]

theorem delay_test (p : Prefix A a (n+i)) (bit : r < 2)
    (c : Choice A (start a r) (rate a r) x C D W) (s : Stops A x E)
    (past : onset a ≤ n+i) (later : n+i+14 ≤ M) (last : Readable a r M y)
    (small : h ≤ 14) (cap : i+h ≤ l) (matchBits : IsDelay (block y n l) (shift a r) i h) :
    E=n+i+h := by
  obtain ⟨pos,keep,miss⟩ := matchBits
  have lower := stream_zero p bit c s past later last (by omega : h-1 ≤ 14)
  have upper := stream_zero p bit c s past later last small
  rw [reduce_block y n i _ _ l (by omega)] at lower
  rw [reduce_block y n i _ _ l cap] at upper
  have := lower.mpr keep
  have := mt upper.mp miss
  omega

theorem stop_exists (p : Prefix A a n) (bit : r < 2) :
    ∃ x C D W E, Lifted.Row A (start a r) (rate a r) x C D W ∧ Stops A x E := by
  obtain ⟨_,_,_,_,row⟩ := (p.window bit).classify
  obtain ⟨E,_,s⟩ := reaches row.toChoice
  exact ⟨_,_,_,_,E,row,s⟩

end Stripes.BorrowTime

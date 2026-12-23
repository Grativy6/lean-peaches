import Price
import ForkFlow
import OldNumerator

/- What does the earlier checker saying "none" actually buy us?
   On an unresolved path, look halfway down the tree. Every extension
   of that input ending gives the same requested public reading. -/
namespace Window.Settling
open Window.K Window.Warning Window.Samples Window.Cover Window.Census Window.Block Finset

theorem disconnected {x y : Option ℕ} (e : combine x y = none) :
    x = none ∨ y = none := by
  cases x <;> cases y <;> simp_all [combine]

theorem missing {k B y : ℕ} (fail : forest k B y = none) :
    ∃ r < 2^k.log2, tree k k.log2 B y B 0 r = none := by
  have go (i : ℕ) (h : harvest k B y i = none) :
      ∃ r < i, tree k k.log2 B y B 0 r = none := by
    induction i with
    | zero => simp [harvest] at h
    | succ i ih =>
      rw [harvest] at h
      rcases disconnected h with l|r
      · obtain ⟨z,lt,hz⟩ := ih l
        exact ⟨z,by omega,hz⟩
      · exact ⟨i,by omega,r⟩
  exact go _ fail

theorem follow {k m B y a r f : ℕ} (small : r < stride m a)
    (fail : tree k m B y f a r = none) (d : ℕ) (lo : a ≤ d) (hi : d ≤ a+f) :
    ∃ z < stride m d, check k m d z B y = none := by
  induction f generalizing r a with
  | zero =>
    rw [tree] at fail
    rw [show d=a by omega]
    exact ⟨r,small,fail⟩
  | succ f ih =>
    rw [tree] at fail
    split at fail
    · contradiction
    rename_i eq
    by_cases stop : d=a
    · subst d
      exact ⟨r,small,eq⟩
    have double : stride m (a+1) = stride m a * 2 := Nat.pow_succ _ _
    rcases disconnected fail with left|right
    · exact ih (by rw [double];omega) left (by omega) (by omega)
    · exact ih (by rw [double];omega) right (by omega) (by omega)

theorem open_at {k B y : ℕ} (fail : forest k B y = none) (d : ℕ) (hi : d ≤ B) :
    ∃ r < stride k.log2 d, check k k.log2 d r B y = none := by
  obtain ⟨r,lt,f⟩ := missing fail
  exact follow (show r < stride k.log2 0 from lt) f d (Nat.zero_le _) (by omega)

theorem end_slope {s d : ℕ} (h : HasDepth s d) : s % 2^(d+1) = 2^d := by
  obtain ⟨w,odd,e⟩ := depth_form h
  rw [e,pow_succ,Nat.mul_mod_mul_left,Nat.odd_iff.mp odd,mul_one]

theorem slope_bounds (k a r : ℕ) (hk : 0<k) :
    let D := slope k r (stride k.log2 a)
    HasDepth D D.trailingZeros ∧ a ≤ D.trailingZeros := by
  let D := slope k r (stride k.log2 a)
  have p : 0 < D := Nat.sub_pos_of_lt (Lift.strict_runs _ _ _ hk
    (Nat.lt_add_of_pos_right (Nat.two_pow_pos (k.log2+a))))
  have val := true_depth p
  refine ⟨val,(depth_at val a).mp ?_⟩
  have h := Lift.period_upper _ _ a (Window.Binary.top k hk).2 r (Nat.zero_le _)
  change 2^a ∣ ways (r+stride k.log2 a) k - ways r k
  rw [←Nat.modEq_iff_dvd' (ways_mono_runs k r _ (by omega))]
  exact Eq.symm h

theorem data_at_middle {k B y r : ℕ} (hk : 0<k)
    (failed : check k k.log2 (B/2) r B y = none) :
    2^B ∣ slope k r (stride k.log2 (B/2)) ∧ ways r k ≡ y [MOD 2^B] := by
  let D := slope k r (stride k.log2 (B/2))
  obtain ⟨val,low⟩ := slope_bounds k (B/2) r hk
  simp only [check,closeAt,along_exact] at failed
  have need : B ≤ 2*(B/2)+2 := by omega
  rw [min_eq_left need] at failed
  split at failed
  · contradiction
  rename_i early
  split at failed
  · contradiction
  rename_i stop
  have d : B ≤ D.trailingZeros := by
    by_contra! shorter
    exact stop ⟨low,by change D.trailingZeros ≤ _;omega,shorter.le,end_slope val⟩
  have witness := (depth_at val B).mpr d
  rw [show min B (ways (r+stride k.log2 (B/2)) k-ways r k).trailingZeros = B from min_eq_left d] at early
  exact ⟨witness,Decidable.byContradiction fun ne => early ⟨Nat.mod_eq_zero_of_dvd witness,ne⟩⟩

theorem filled {k B y : ℕ} (hk : 0<k) (fail : forest k B y = none) :
    ∃ r < stride k.log2 (B/2),
      2^B ∣ slope k r (stride k.log2 (B/2)) ∧
      ∀ t : ℕ, ways (r+stride k.log2 (B/2)*t) k ≡ y [MOD 2^B] := by
  obtain ⟨r,lt,g⟩ := open_at fail (B/2) (by omega)
  obtain ⟨d,e⟩ := data_at_middle hk g
  exact ⟨r,lt,d,fun t =>
    (identical (Window.Binary.top k hk).2 (by omega) d t).trans e⟩

end Window.Settling

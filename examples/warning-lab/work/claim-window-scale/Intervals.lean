import LengthWindow
namespace Window.Scale
open Window.EvenRoot Window.Turn Window.K Window.Warning

theorem room {m v w a : ℕ} (p : 0<m) (base : BaseReady m v)
    (pr : Price m a) (sq : (2*m)^2≤2^v) (av : a≤v)
    (budget : m*w≤v-a+credit m) : Room m v w := by
  refine ⟨p,base,sq,a,v-a,pr,?_,budget⟩
  rw [Nat.sub_add_cancel av]
  exact Nat.le_mul_of_pos_right _ (deep p).1

theorem later {m v u w : ℕ} (r : Room m u w) (le : u≤v) : Room m v w := by
  obtain ⟨p,t,sq,a,d,pr,f,b⟩ := r
  exact ⟨p,higher t le,sq.trans (Nat.pow_le_pow_right (by decide) le),a,d,pr,f.trans (Nat.mul_le_mul_right _ le),b⟩

-- For each even allowance the guaranteed band has unbounded width.
-- All later bands with the same width inherit the same decoder.
theorem eventual (m : ℕ) (p : 0<m) :
    ∃ C, ∀ (v w : ℕ), m*w+C≤v → Room m v w := by
  obtain ⟨a,pa⟩ := price_exists m
  obtain ⟨u,pu⟩ := ready_exists m
  let l := ((2*m)^2).log2+1
  have lim : (2*m)^2≤2^l := Nat.le_of_lt Nat.lt_log2_self
  refine ⟨a+u+l,fun v w h => ?_⟩
  exact room p (higher pu (by omega)) pa (lim.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (by omega) (by omega)

theorem count_two (m : ℕ) (p : 0<m) :
    ∃ C, ∀ (v w : ℕ), m*w+C≤v → ∀ s : Finset ℕ,
      (∀ n∈s, BandHit m v w n) → s.card≤2 := by
  obtain ⟨C,h⟩ := eventual m p
  exact ⟨C,fun v w hw _ => two_max (h v w hw) _⟩

-- For n,r in one such interval, the lower-cost exponent bit suffices.
theorem reconstruct (m : ℕ) (p : 0<m) :
    ∃ C, ∀ (v w : ℕ), m*w+C≤v → ∃ read : Fin 2 → ℕ,
      ∀ n, BandHit m v w n → read (label n m) = n := by
  classical
  obtain ⟨C,h⟩ := eventual m p
  refine ⟨C,fun v w hw => ?_⟩
  let answers (i : Fin 2) (n : ℕ) := BandHit m v w n ∧ label n m=i
  let read := fun i => if e : ∃ n, answers i n then e.choose else 0
  refine ⟨read,fun n hn => ?_⟩
  have e : ∃ r, answers (label n m) r := ⟨n,hn,rfl⟩
  rw [show read (label n m)=e.choose by simp [read,e]]
  exact separate (h v w hw) e.choose_spec.1 hn e.choose_spec.2

end Window.Scale

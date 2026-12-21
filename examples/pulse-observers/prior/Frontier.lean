import Ceiling

/- One continuous family, including the two earlier endpoint solutions.
   The value below the floor is only a total-function convention.
   Feasibility always requires the separate floor test. -/
noncomputable section
namespace Frontier
open Support Ten Change Gentle Enclose Ceiling Rival Basket Set

structure Bounds where
  p : ℝ
  q : ℝ
  e : ℝ
  low : 0.29880046 ≤ p ∧ p ≤ 0.29880047
  high : 0.86188966 ≤ q ∧ q ≤ 0.86188971
  least : 0.35148377 ≤ e ∧ e ≤ 0.35148379
  ratio : q^3 = 24*p^3
  free : total p q = B 3
  even : total e e = B 3

theorem endpoints_exist : Nonempty Bounds := by
  obtain ⟨t,⟨l,r⟩,eq⟩ := cube
  obtain ⟨a,⟨u,v⟩,h⟩ := roots l r
  obtain ⟨b,z,k⟩ := equal_root
  have lo := mul_le_mul l u (by norm_num) (by linarith)
  have hi := mul_le_mul r v (by linarith) (by norm_num)
  exact ⟨⟨a,t*a,b,⟨u,v⟩,⟨by linarith,by linarith⟩,z,by rw [mul_pow,eq],h,k⟩⟩

def limits := Classical.choice endpoints_exist

variable (s : Bounds)

theorem pOK : earlyOK s.p :=
  ⟨by linarith [s.low.1,tail_bounds.2],by linarith [s.low.2]⟩

theorem eOK : earlyOK s.e :=
  ⟨by linarith [s.least.1,tail_bounds.2],by linarith [s.least.2]⟩

theorem qOK : lateOK s.q :=
  ⟨by linarith [s.high.1,tail_bounds.2],by linarith [s.high.2]⟩

theorem pe : s.p < s.e := by linarith [s.low.2,s.least.1]
theorem eqOrder : s.e < s.q := by linarith [s.least.2,s.high.1]

def later (h : ℝ) := min (max s.e h) s.q

theorem later_range (h : ℝ) : s.e ≤ later s h ∧ later s h ≤ s.q :=
  ⟨le_min (le_max_left _ _) (eqOrder s).le,min_le_right _ _⟩

theorem between {h : ℝ} (h₁ : s.e ≤ h) (h₂ : h ≤ s.q) :
    later s h = h := by rw [later,max_eq_right h₁,min_eq_left h₂]

theorem exists_early (h : ℝ) :
    ∃ a, (s.p ≤ a ∧ a ≤ s.e) ∧ total a (later s h) = B 3 :=
  root (pOK s) (eOK s) (pe s).le (later_range s h).1 (later_range s h).2 (qOK s) s.free s.even

def first (h : ℝ) := Classical.choose (exists_early s h)
def value (h : ℝ) := wave (first s h) (later s h)
def schedule (h : ℝ) := plan (first s h) (later s h)

theorem spec (h : ℝ) :
    (s.p ≤ first s h ∧ first s h ≤ s.e) ∧ total (first s h) (later s h) = B 3 :=
  Classical.choose_spec (exists_early s h)

theorem firstOK (h : ℝ) : earlyOK (first s h) :=
  ⟨(pOK s).1.trans (spec s h).1.1,(spec s h).1.2.trans (eOK s).2⟩

theorem laterOK (h : ℝ) : lateOK (later s h) :=
  ⟨(eOK s).1.trans (later_range s h).1,(later_range s h).2.trans (qOK s).2⟩

theorem only_root {h a : ℝ} (lo : s.e ≤ h) (hi : h ≤ s.q)
    (inc : earlyOK a) (hit : total a h = B 3) : a = first s h :=
  Change.unique inc (firstOK s h) (laterOK s h)
    (by rw [(spec s h).2,between s lo hi,hit])

theorem floor_value : value s s.e = wave s.e s.e := by
  have e := only_root s le_rfl (eqOrder s).le (eOK s) s.even
  rw [value,← e,between s le_rfl (eqOrder s).le]

theorem free_value {h : ℝ} (l : s.q ≤ h) : value s h = wave s.p s.q := by
  have e : later s h = s.q := min_eq_right (l.trans (le_max_right _ _))
  have p := Change.unique (firstOK s h) (pOK s) (laterOK s h)
    ((spec s h).2.trans (by rw [e,s.free]))
  rw [value,e,p]

theorem active {h : ℝ} (lo : s.e ≤ h) (hi : h ≤ s.q) :
    Best h (value s h) := by
  have ep := firstOK s h
  have u := laterOK s h
  have b := spec s h
  have v := later_range s h
  have ratio : (later s h)^3 ≤ 24*(first s h)^3 := by
    have q := pow_le_pow_left₀ (tail_pos.le.trans u.1) v.2 3
    have w := pow_le_pow_left₀ (tail_pos.le.trans (pOK s).1) b.1.1 3
    linarith only [q,w,s.ratio]
  have ans := optimal ep u (b.1.2.trans v.1) ratio b.2
  change Best h (wave (first s h) (later s h))
  rw [between s lo hi] at ans ⊢
  exact ans

theorem schedule_works {h : ℝ} (lo : s.e ≤ h) :
    reads (schedule s h) ∧ each (schedule s h) h ∧ covers (schedule s h) (value s h) := by
  have a := firstOK s h
  have b := laterOK s h
  have e := spec s h
  have l := later_range s h
  have k := attainable a.1 b.1 (by linarith [a.2]) (by linarith [b.2]) (bounded a b) e.2
  have z : later s h ≤ h := by rw [later,max_eq_right lo];exact min_le_left _ _
  exact ⟨k.1,each_mono (bound_plan a (e.1.2.trans l.1)) z,k.2⟩

theorem minimum_cap {v : ℕ → ℝ} {h : ℝ} (r : reads v) (k : each v h) : s.e ≤ h := by
  have a := eOK s
  exact (best_each a.1 a.2 (bounded a ⟨a.1,by linarith [a.2]⟩) s.even).2.2 _ _ r k

theorem optimal_value {h : ℝ} (lo : s.e ≤ h) : Best h (value s h) := by
  rcases le_total h s.q with inside|outside
  · exact active s lo inside
  have p := pOK s
  have q := qOK s
  have best := best_final p.1 q.1 p.2 (by linarith [q.2]) s.ratio (bounded p q) s.free
  refine ⟨⟨_,schedule_works s lo⟩,?_⟩
  rintro w ⟨v,r,_,cov⟩
  rw [free_value s outside]
  exact best.2.2 v w r cov

/-- Sharp two-budget test. Equality works for both budgets. -/
theorem exact_iff (h W : ℝ) : Possible h W ↔ s.e ≤ h ∧ value s h ≤ W := by
  constructor
  · rintro ⟨v,r,k,l⟩
    have ok := minimum_cap s r k
    exact ⟨ok,(optimal_value s ok).2 W ⟨v,r,k,l⟩⟩
  · rintro ⟨lo,hW⟩
    obtain ⟨v,r,e,c⟩ := (optimal_value s lo).1
    exact ⟨v,r,e,fun f t z a b k g => (c f t z a b k g).trans
      (mul_le_mul_of_nonneg_left hW pp_pos.le)⟩

theorem mandatory {h : ℝ} (lo : s.e ≤ h) (hi : h < s.q)
    {v : ℕ → ℝ} (r : reads v) (e : each v h) (c : covers v (value s h)) :
    v 14 = h ∧ v 15 = h ∧ v 16 = Support.tail := by
  have p := firstOK s h
  have q := laterOK s h
  have k := spec s h
  unfold value at c
  rw [between s lo hi.le] at q k c
  have lt := pow_lt_pow_left₀ hi (tail_pos.le.trans q.1) (by decide : (3:ℕ) ≠ 0)
  have le := pow_le_pow_left₀ (tail_pos.le.trans (pOK s).1) k.1.1 3
  exact binding p q (by linarith only [lt,le,s.ratio]) k.2 r e c

end Frontier

import TwoReadings

/- Room A. Keep one more lag of the Pascal shift. Below column 2p,
   two applications of the remaining error spend an extra factor of two.
   The peeling argument generalizes Window.Samples.scaled. -/
namespace ShiftError
open Window.K Window.Warning Window.Samples
set_option maxHeartbeats 1600000

def adj (m a : ℕ) (f : Grid) : Grid :=
  fun n k => err (m+1) a f n k - (2:ℤ)^(a+1)*lag (2^m) f n k

theorem pascal {f : Grid} (p : Pascal f) (m a : ℕ) : Pascal (adj m a f) :=
  (p.error _ _).subSMul (p.lagged _) _

theorem low (m a n j : ℕ) (h : j < 2^(m+1)) :
    (2:ℤ)^(a+2) ∣ adj m a total n j := by
  have e : adj m a total n j = err m (a+1) total n j := by
    unfold adj err
    rw [show lag (2^(m+1)) total n j=0 from ite_eq_right (by omega),
      mul_zero,sub_zero,show m+1+a=m+(a+1) by omega]
  rw [e]
  exact err_total _ _ _ _ (by rw [pow_succ'] at h;exact h)

theorem wide (m a n j : ℕ) (h : j < 2*2^(m+1)) :
    (2:ℤ)^(a+1) ∣ adj m a total n j :=
  dvd_sub (err_total _ _ _ _ h) (dvd_mul_right _ _)

-- Remove the first column from a Pascal grid after subtracting the
-- corresponding multiple of the all-ones initial row.
def peel (f : Grid) : Grid := fun n i => f n (i+1) - f 0 0*total n (i+1)

theorem next_grid {f : Grid} (hf : Pascal f) : Pascal (peel f) := by
  have s := hf.subSMul total_pascal (f 0 0)
  constructor
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have e := s.add n 0
      change peel f (n+1) 0 = peel f n 0 + (f n 0-f 0 0*total n 0) at e
      rw [e,ih,hf.first n,show total n 0=1 by simp [total,zero_limit],mul_one,sub_self,add_zero]
  · exact fun n i => s.add n (i+1)

theorem shift {f : Grid} (hf : Pascal f) (n k d : ℕ) :
    lag d (peel f) n k =
      lag d f n (k+1) - f 0 0 * lag d total n (k+1) := by
  unfold lag
  by_cases lo : d ≤ k
  · simp only [ite_eq_left lo,ite_eq_left (show d≤k+1 by omega),peel,
      show k+1-d=k-d+1 by omega]
  by_cases edge : d=k+1
  · rw [edge];simp [hf.first,total,zero_limit]
  · simp [lo,show ¬d≤k+1 by omega]

theorem transfer {f : Grid} (hf : Pascal f) (m a n k : ℕ) (D : ℤ)
    (init : ∀ i < k, ∀ j, i+j ≤ k → D ∣ f 0 i * adj m a total n j) :
    D ∣ adj m a f n k := by
  induction k generalizing f with
  | zero => simp [adj,err,delta,lag,hf.first]
  | succ k ih =>
    have part : D ∣ adj m a (peel f) n k := by
      apply ih (next_grid hf)
      intro i hi j hj
      rw [peel,show total 0 (i+1)=1 by simp [total,ways],mul_one,sub_mul]
      exact dvd_sub (init _ (by omega) _ (by omega)) (init _ (by omega) _ (by omega))
    have eq : adj m a f n (k+1) = adj m a (peel f) n k + f 0 0 * adj m a total n (k+1) := by
      unfold adj err delta
      rw [shift hf,shift hf]
      unfold peel
      ring
    rw [eq]
    exact dvd_add part (init _ (by omega) _ (by omega))

theorem square (m a n k : ℕ) (hi : k < 2*2^(m+1)) :
    (2:ℤ)^(2*a+3) ∣ adj m a (adj m a total) n k := by
  apply transfer (pascal total_pascal _ _)
  intro i _ j sum
  by_cases left : i<2^(m+1)
  · rw [show 2*a+3=a+2+(a+1) by omega,pow_add]
    exact mul_dvd_mul (low _ _ _ _ left) (wide _ _ _ _ (by omega))
  · rw [show 2*a+3=a+1+(a+2) by omega,pow_add]
    exact mul_dvd_mul (wide _ _ _ _ (by omega)) (low _ _ _ _ (by omega))

theorem expansion (m a n k : ℕ) (lo : 2^(m+1)≤k) (hi : k < 2*2^(m+1)) :
    curve (m+1) a n k =
    adj m a (adj m a total) n k +
    (2:ℤ)^(a+1)*adj m a total n (k-2^(m+1)) +
    (2:ℤ)^(a+2)*adj m a total n (k-2^m) +
    (2:ℤ)^(2*a+2)*(total n (k-2^(m+1))+lag (2^m) total n (k-2^(m+1))) := by
  have twice := pow_succ' (2:ℕ) m
  have l1 : 2^m≤k := by omega
  have l2 : 2^m≤k-2^m := by omega
  have l3 : ¬2^(m+1)≤k-2^(m+1) := by omega
  have eq : k-2^m-2^m=k-2^(m+1) := by omega
  have sw : k-2^m-2^(m+1)=k-2^(m+1)-2^m := by omega
  have aa : (2:ℤ)^(2*a+2)=2^(a+1)*2^(a+1) := by rw [←pow_add];congr 1;omega
  unfold curve adj err delta lag
  by_cases reach : 2^m≤k-2^(m+1)
  · have reach' : 2^(m+1)≤k-2^m := by omega
    simp only [ite_eq_left lo,ite_eq_left l1,ite_eq_left l2,ite_eq_right l3,ite_eq_left reach,
      ite_eq_left reach',eq,sw,aa,pow_succ (2:ℤ) (a+1),pow_succ (2:ℤ) a]
    ring
  · have reach' : ¬2^(m+1)≤k-2^m := by omega
    simp only [ite_eq_left lo,ite_eq_left l1,ite_eq_left l2,ite_eq_right l3,ite_eq_right reach,
      ite_eq_right reach',eq,aa,pow_succ (2:ℤ) (a+1),pow_succ (2:ℤ) a]
    ring

def marker (m k n : ℕ) := ways (n+2^m) (k-2^(m+1))

theorem shifted (m n j : ℕ) (hi : j < 2^(m+1)) :
    (2:ℤ) ∣ total n j + lag (2^m) total n j - total (n+2^m) j := by
  have e := dvd_neg.mpr (err_total m 0 n j (by rw [pow_succ'] at hi;exact hi))
  simp only [err,delta,pow_zero,one_mul,Nat.add_zero] at e
  exact e.trans (dvd_of_eq (by ring))

theorem curve_bit (m a n k : ℕ) (lo : 2^(m+1)≤k) (hi : k < 2*2^(m+1)) :
    (2:ℤ)^(2*a+3) ∣ curve (m+1) a n k - 2^(2*a+2)*marker m k n := by
  rw [expansion m a n k lo hi,add_sub_assoc,←mul_sub]
  refine dvd_add (dvd_add (dvd_add (square _ _ _ _ hi) ?_) ?_) ?_
  · rw [show 2*a+3=a+1+(a+2) by omega,pow_add]
    exact mul_dvd_mul (dvd_refl _) (low _ _ _ _ (by omega))
  · rw [show 2*a+3=a+2+(a+1) by omega,pow_add]
    exact mul_dvd_mul (dvd_refl _) (wide _ _ _ _ (by omega))
  · rw [pow_succ (2:ℤ) (2*a+2)]
    exact mul_dvd_mul (dvd_refl _) (shifted _ _ _ (by omega))

theorem marker_same (m n r k : ℕ) (hi : k < 2*2^(m+1)) :
    marker m k (n+2^(m+1)*r) % 2 = marker m k n % 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have l : k-2^(m+1)<2*2^m := by rw [←pow_succ'];omega
    unfold marker at *
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm n,
      show n+2^(m+1)+2^(m+1)*r+2^m=n+2^(m+1)*r+2^m+2^(m+1) by omega]
    exact (Lift.period_upper m _ 1 l _ (by omega)).trans ih

theorem curve_at (m a n k t : ℕ) (lo : 2^(m+1)≤k) (hi : k < 2*2^(m+1)) :
    (2:ℤ)^(2*a+3) ∣ curve (m+1) a (n+stride (m+1) a*t) k - 2^(2*a+2)*marker m k n := by
  have same : marker m k n ≡ marker m k (n+stride (m+1) a*t) [MOD 2] := by
    rw [stride,pow_add,mul_assoc]
    exact (marker_same _ _ _ _ hi).symm
  have step : (2:ℤ)^(2*a+3) ∣ (2:ℤ)^(2*a+2)*
      (marker m k (n+stride (m+1) a*t) - (marker m k n:ℤ)) := by
    rw [pow_succ]
    exact mul_dvd_mul (dvd_refl _) (Nat.modEq_iff_dvd.mp same)
  exact (dvd_add (curve_bit m a (n+stride (m+1) a*t) k lo hi) step).trans (dvd_of_eq (by ring))

-- A pair of forecast steps adds one curvature term. The twice-counted
-- drift of the first slope has already disappeared at this precision.
theorem predict (m a k n t : ℕ) (lo : 2^(m+1)≤k) (hi : k < 2*2^(m+1)) :
    forecast k n (stride (m+1) a) t + 2^(2*a+2)*(t/2)*marker m k n ≡
      ways (n+stride (m+1) a*t) k [MOD 2^(2*a+3)] := by
  rw [Nat.modEq_iff_dvd,forecast]
  push_cast
  rw [cast_slope]
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one => simp [delta,total]
  | more t ih _ =>
    have slope_step := same_slope (m+1) a k n t hi
    have twice := mul_dvd_mul (dvd_refl (2:ℤ)) slope_step
    rw [←pow_succ'] at twice
    have d := dvd_add (dvd_add ih (curve_at m a n k t lo hi)) twice
    refine d.trans (dvd_of_eq ?_)
    rw [show ((t+2:ℕ):ℤ)/2=(t:ℤ)/2+1 by omega]
    push_cast
    rw [show n+stride (m+1) a*(t+2)=n+stride (m+1) a*t+stride (m+1) a+stride (m+1) a by ring]
    unfold curve delta total stride
    ring

-- Changing the stride by an odd factor does not alter the decision.
-- Compare the old points indexed u and ut and subtract t copies of
-- the discrepancy at u.
theorem odd_stride (m a k n t u : ℕ) (lo : 2^(m+1)≤k) (hi : k < 2*2^(m+1)) :
    forecast k n (stride (m+1) a*(2*u+1)) t + 2^(2*a+2)*(t/2)*marker m k n ≡
      ways (n+stride (m+1) a*(2*u+1)*t) k [MOD 2^(2*a+3)] := by
  have p := predict m a k n ((2*u+1)*t) lo hi
  have q := predict m a k n (2*u+1) lo hi
  have eq : (2*u+1)*t/2=u*t+t/2 := by
    rw [add_mul,one_mul,mul_assoc]
    omega
  rw [eq] at p
  rw [show (2*u+1)/2=u by omega] at q
  rw [Nat.modEq_iff_dvd,forecast] at p q ⊢
  push_cast at p q ⊢
  rw [cast_slope] at p q ⊢
  have d := dvd_sub p (dvd_mul_of_dvd_right q (t:ℤ))
  apply d.trans
  rw [mul_assoc (stride (m+1) a) (2*u+1) t]
  apply dvd_of_eq
  unfold delta total
  ring

theorem same_iff (m a k n t u : ℕ) (lo : 2^(m+1)≤k) (hi : k < 2*2^(m+1)) :
    (forecast k n (stride (m+1) a*(2*u+1)) t ≡
      ways (n+stride (m+1) a*(2*u+1)*t) k [MOD 2^(2*a+3)]) ↔
      t%4<2 ∨ marker m k n%2=0 := by
  have h := odd_stride m a k n t u lo hi
  rw [show 2^(2*a+3)=2^(2*a+2)*2 by exact Nat.pow_succ _ _] at h ⊢
  have reduce {x y q z : ℕ} (he : x+y ≡ z [MOD q]) : x ≡ z [MOD q] ↔ x ≡ x+y [MOD q] :=
    ⟨fun w => w.trans he.symm,fun w => w.trans he⟩
  rw [reduce h, Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    mul_assoc, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)]
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one (t/2) with e|e <;> rw [e] <;> simp <;> omega

theorem odd_within (n j : ℕ) : ∃ i ≤ j, ways (n+i) j % 2 = 1 := by
  induction j with
  | zero => exact ⟨0,le_rfl,by simp [zero_limit]⟩
  | succ j ih =>
    obtain ⟨i,l,o⟩ := ih
    by_cases y : ways (n+i) (j+1) % 2 = 1
    · exact ⟨i,by omega,y⟩
    exact ⟨i+1,by omega,by rw [←Nat.add_assoc,ways];omega⟩

-- The lower example persists past every starting cutoff. After
-- translating by half a block, its first r rows are the saturated
-- counts for 1 through r, read modulo two.
theorem quiet (m k start : ℕ) (hi : k < 2*2^(m+1)) :
    ∃ n ≥ start, ∀ j < k-2^(m+1), marker m k (n+j)%2=0 := by
  have hs := Nat.le_mul_of_pos_left start (Nat.two_pow_pos (m+1))
  refine ⟨2^m+1+2^(m+1)*start,by omega,?_⟩
  intro j hj
  rw [show 2^m+1+2^(m+1)*start+j=2^m+1+j+2^(m+1)*start by omega,
    marker_same _ _ _ _ hi,marker,show 2^m+1+j+2^m=j+1+2^(m+1) by rw [pow_succ];omega]
  have bound : k-2^(m+1)<2*2^m := by rw [←pow_succ'];omega
  have e := Lift.period_upper m _ 1 bound (j+1) (Nat.zero_le _)
  change ways _ _ % 2 = ways _ _ % 2 at e
  rw [e,saturated _ _ (by omega),Nat.pow_succ,Nat.mul_mod_left]

theorem exact_window (m a k t u start w : ℕ) (lo : 2^(m+1)≤k) (hi : k < 2*2^(m+1)) :
    (∀ n ≥ start, ∃ j ≤ w,
     ¬ forecast k (n+j) (stride (m+1) a*(2*u+1)) t ≡
       ways ((n+j)+stride (m+1) a*(2*u+1)*t) k [MOD 2^(2*a+3)]) ↔
    2 ≤ t%4 ∧ k-2^(m+1) ≤ w := by
  constructor
  · intro all
    obtain ⟨n,l,h⟩ := quiet m k start hi
    obtain ⟨j,le,d⟩ := all n l
    rw [same_iff _ _ _ _ _ _ lo hi] at d
    exact ⟨by omega,le_trans (Nat.le_of_not_gt (fun q => d (Or.inr (h j q)))) le⟩
  · rintro ⟨bad,enough⟩ n _
    obtain ⟨j,le,h⟩ := odd_within (n+2^m) (k-2^(m+1))
    refine ⟨j,by omega,?_⟩
    rw [same_iff _ _ _ _ _ _ lo hi, marker, Nat.add_right_comm n j]
    omega

theorem exact_odd (m a k b start u : ℕ) (lo : 2^(m+1)≤k) (hi : k < 2*2^(m+1)) :
    (∀ n ≥ start, ∀ t, forecast k n (stride (m+1) a*(2*u+1)) t ≡
      ways (n+stride (m+1) a*(2*u+1)*t) k [MOD 2^b]) ↔ b ≤ 2*a+2 := by
  constructor
  · intro all
    obtain ⟨j,_,h⟩ := (exact_window m a k 2 u start _ lo hi).mpr ⟨by decide,le_rfl⟩ start le_rfl
    apply Nat.le_of_not_gt
    intro big
    exact h ((all _ (by omega : start≤start+j) 2).of_dvd (Nat.pow_dvd_pow _ big))
  · intro le n _ t
    have eq := (odd_stride m a k n t u lo hi).of_dvd (Nat.pow_dvd_pow 2 (by omega : 2*a+2≤2*a+3))
    rw [Nat.ModEq,mul_assoc,Nat.add_mul_mod_self_left] at eq
    exact Nat.ModEq.of_dvd (Nat.pow_dvd_pow _ le) eq

end ShiftError

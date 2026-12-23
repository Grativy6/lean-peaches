import Gap
import Mathlib.Tactic

/- Subtract the first visible term of a large Pascal shift.
   Here f is any integer-valued row recurrence with constant column zero.
   The residual is another row recurrence, so the rule can be iterated. -/
namespace Window.Samples
open Window.K Window.Warning
abbrev Grid := ℕ → ℕ → ℤ

structure Pascal (f : Grid) : Prop where
  first (n : ℕ) : f n 0 = f 0 0
  add (n k : ℕ) : f (n+1) (k+1) = f n (k+1) + f n k

def total : Grid := fun n k => ways n k
def lag (d : ℕ) (f : Grid) : Grid := fun n k => if d ≤ k then f n (k-d) else 0
def delta (q : ℕ) (f : Grid) : Grid := fun n k => f (n+q) k - f n k
def err (m a : ℕ) (f : Grid) : Grid :=
  fun n k => delta (2^(m+a)) f n k - (2:ℤ)^a * lag (2^m) f n k

theorem total_pascal : Pascal total where
  first n := by simp [total,zero_limit]
  add n k := by simp only [total,ways,Nat.cast_add]

theorem Pascal.lagged {f : Grid} (h : Pascal f) (d : ℕ) : Pascal (lag d f) where
  first n := by simp [lag,h.first]
  add n k := by
    unfold lag
    by_cases lo : d ≤ k
    · rw [ite_eq_left lo,ite_eq_left (show d ≤ k+1 by omega),ite_eq_left (show d ≤ k+1 by omega),
        show k+1-d=k-d+1 by omega,h.add]
    by_cases edge : d=k+1
    · rw [edge];simp [h.first]
    · simp [lo,show ¬d ≤ k+1 by omega]

theorem Pascal.differenced {f : Grid} (h : Pascal f) (q : ℕ) : Pascal (delta q f) where
  first n := by simp [delta,h.first]
  add n k := by
    unfold delta
    rw [Nat.succ_add,h.add,h.add]
    ring

theorem Pascal.subSMul {f g : Grid} (hf : Pascal f) (hg : Pascal g) (c : ℤ) :
    Pascal (fun n k => f n k - c*g n k) where
  first n := by simp only [hf.first,hg.first]
  add n k := by rw [hf.add,hg.add];ring

theorem Pascal.error {f : Grid} (h : Pascal f) (m a : ℕ) : Pascal (err m a f) :=
  (h.differenced _).subSMul (h.lagged _) _

theorem err_total (m a n k : ℕ) (hi : k < 2*2^m) :
    (2:ℤ)^(a+1) ∣ err m a total n k := by
  have h : ways n k + 2^a * Lift.response (2^m) n k ≡ ways (n+2^(m+a)) k [MOD 2^(a+1)] :=
    Eq.symm (Lift.pulse _ _ _ _ hi)
  rw [Nat.modEq_iff_dvd] at h
  push_cast at h
  rw [err,delta,←sub_add_eq_sub_sub]
  have v : lag (2^m) total n k = (Lift.response (2^m) n k : ℤ) := by
    unfold lag total Lift.response
    split <;> simp
  rwa [v]

-- To control a difference at k it suffices to know the initial entries
-- strictly below k. The entry at k is a free additive constant.
theorem scaled {f : Grid} (hf : Pascal f) (m a n k : ℕ) (hi : k < 2*2^m)
    (D : ℤ) (init : ∀ j < k, D ∣ f 0 j) :
    D * 2^(a+1) ∣ err m a f n k := by
  induction k generalizing f with
  | zero => simp [err,delta,lag,hf.first]
  | succ k ih =>
    let g : Grid := fun x j => f x (j+1) - f 0 0 * total x (j+1)
    have step := hf.subSMul total_pascal (f 0 0)
    have pg : Pascal g := by
      constructor
      · intro x
        induction x with
        | zero => rfl
        | succ x h =>
          have v := step.add x 0
          change g (x+1) 0 = g x 0 + (f x 0 - f 0 0 * total x 0) at v
          rw [v,h,hf.first x,show total x 0 = 1 by simp [total,zero_limit],mul_one,sub_self,add_zero]
      · exact fun x j => step.add x (j+1)
    have c := init 0 (by omega)
    have e := ih pg (by omega) (fun j hj =>
      dvd_sub (init _ (by omega)) (dvd_mul_of_dvd_left c _))
    have shift : lag (2^m) g n k =
        lag (2^m) f n (k+1) - f 0 0 * lag (2^m) total n (k+1) := by
      unfold lag
      by_cases lo : 2^m ≤ k
      · simp only [ite_eq_left lo,ite_eq_left (show 2^m≤k+1 by omega),g,
          show k+1-2^m=k-2^m+1 by omega]
      by_cases edge : 2^m=k+1
      · rw [edge]
        simp [hf.first,total,zero_limit]
      · simp [lo,show ¬2^m≤k+1 by omega]
    have split : err m a f n (k+1) = err m a g n k + f 0 0 * err m a total n (k+1) := by
      unfold err delta
      rw [shift]
      unfold g
      ring
    rw [split]
    exact dvd_add e (mul_dvd_mul c (err_total _ _ _ _ hi))

end Window.Samples

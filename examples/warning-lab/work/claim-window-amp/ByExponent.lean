import OddFrontier
import Between
namespace Window.Amp
open Window.K Window.Warning

-- Scan exponents, using exactly d bracket decisions per trial.
-- Starting the interval at one allows n+1 = 2^d at the top.
def address (k d b : ℕ) := locate k (2^b) d 1 - 1

theorem bounds (k x d a : ℕ) :
    a≤locate k x d a ∧ locate k x d a<a+2^d := by
  induction d generalizing a with
  | zero => simp [locate]
  | succ d ih =>
    rw [locate,pow_succ]
    dsimp only
    split
    · have := ih (a+2^d);omega
    · have := ih a;omega

theorem within (k d b : ℕ) : address k d b<2^d := by
  unfold address
  have := bounds k (2^b) d 1
  omega

theorem encoded {k d b n : ℕ} (lo : 2≤k) (late : 2*k+1<n) (sm : n<2^d)
    (power : ways n k=2^b) :
    2*k < b ∧ b≤d*k ∧ address k d b=n := by
  have h := price_fixed (by omega) late power
  have top_lt : top k n < 2^(d*k) := by
    rw [top_eq,pow_mul]
    exact (Nat.choose_le_pow n k).trans_lt (Nat.pow_lt_pow_left sm (by omega))
  have lt := (Nat.log2_lt (by rw [top_eq];exact (Nat.choose_pos (by omega)).ne' :
    top k n≠0)).mpr top_lt
  refine ⟨Window.Delay.high_power (by omega) late power,by rw [h,exponent];omega,?_⟩
  rw [address,locate_ok (unique_row lo late power).1 _ _ (by omega) (by omega),
    Nat.add_sub_cancel]

def trial (k d b : ℕ) : Option ℕ :=
  let n := address k d b
  if 2*k+1<n ∧ exponent k n=b ∧ answer k n=true then some n else none

theorem trial_iff {k : ℕ} (lo : 2≤k) (d b n : ℕ) :
    trial k d b=some n ↔ n<2^d ∧ 2*k+1<n ∧ ways n k=2^b := by
  unfold trial
  dsimp only
  constructor
  · split
    · rename_i t
      intro h
      have e := Option.some.inj h
      rw [e] at t
      refine ⟨e ▸ within k d b,t.1,?_⟩
      have q := target_right (by omega) t.1 ((correct _ _).mp t.2.2)
      rw [target,t.2.1] at q
      exact q
    · intro h;contradiction
  · rintro ⟨l,u,q⟩
    have e := (encoded lo u l q).2.2
    have h : Extra n k := (power_iff _ _).mpr ⟨by omega,b,q⟩
    rw [e,ite_eq_left ⟨u,(price_fixed (by omega) u q).symm,(correct k n).mpr h⟩]

def count (k d : ℕ) := d*k-2*k

def other (k d : ℕ) :=
  (List.range (count k d)).filterMap fun i => trial k d (2*k+1+i)

theorem enumerate {k : ℕ} (lo : 2≤k) (d n : ℕ) :
    n∈other k d ↔ n<2^d ∧ 2*k+1<n ∧ Extra n k := by
  simp only [other,List.mem_filterMap,List.mem_range,trial_iff lo]
  constructor
  · rintro ⟨i,_,l,u,p⟩
    exact ⟨l,u,(power_iff _ _).mpr ⟨by omega,_,p⟩⟩
  · rintro ⟨l,u,h⟩
    obtain ⟨_,b,p⟩ := (power_iff _ _).mp h
    obtain ⟨l₁,l₂,_⟩ := encoded lo u l p
    refine ⟨b-(2*k+1),by unfold count;omega,l,u,?_⟩
    rwa [Nat.add_sub_of_le l₁]

def everyOdd (k : ℕ) := (2*k+1) :: other k (2*k-1)

theorem all_odd {k : ℕ} (lo : 3≤k) (odd : Odd k) (n : ℕ) :
    n∈everyOdd k ↔ Extra n k := by
  rw [everyOdd,List.mem_cons,enumerate (by omega : 2≤k)]
  constructor
  · rintro (rfl|⟨_,_,h⟩)
    · exact halfway _
    · exact h
  · intro h
    rcases (lower_half _ _ h).eq_or_lt with e|l
    · exact .inl e.symm
    · exact .inr ⟨Window.Block.band_bits _ _ lo odd h,l,h⟩

theorem price (k : ℕ) :
    count k (2*k-1)=k*(2*k-3) := by
  unfold count
  rw [←Nat.sub_mul,show 2*k-1-2=2*k-3 by omega,mul_comm]

end Window.Amp

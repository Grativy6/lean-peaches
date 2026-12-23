import DuoGrid

noncomputable section
namespace Stripes.Duo
open Deep Stripes.Continue Finset

variable {a n p d m N x k t y s : ℕ}

theorem last_separation {u v i : ℕ} (step : pairAt k a d m y=outcome u v i) :
    watch k a d m y 1=.divided ↔ u%2=v%2 ∧ i%2=u%2 := by
  rw [watch,step]
  by_cases same : u%2=v%2
  · by_cases left : i%2=u%2
    · rw [outcome,ite_eq_left same,ite_eq_left left]
      simp [same,left]
    rw [outcome,ite_eq_left same,ite_eq_right left]
    simp [same];omega
  by_cases left : i=u
  · rw [outcome,ite_eq_right same,ite_eq_left left]
    simp [watch,same]
  by_cases right : i=v
  · rw [outcome,ite_eq_right same,ite_eq_right left,ite_eq_left right]
    simp [watch,same]
  rw [outcome,ite_eq_right same,ite_eq_right left,ite_eq_right right]
  simp [same]

/-- At the final step the first of the two new bits decides whether
    there is separation. It need not decide a loss. -/
theorem one_bit (b : Live x a n p d m y) (r : Reach d p (m+1) N)
    (same : k%2^(widthAt d m+1)=x%2^(widthAt d m+1)) :
    watch k a d m y 1=.divided ↔ watch x a d m y 1=.divided := by
  have low := trim (Nat.le_succ _) same
  have band := b.band (r.earlier (Nat.le_succ _))
  obtain ⟨u,v,rule⟩ := band.rule r
  have parity : highBits k (widthAt d m)%2=highBits x (widthAt d m)%2 := by
    rw [low_bits,low_bits]
    exact (digit_agree low 1).mp same
  rw [last_separation (rule.rule k low),last_separation (rule.rule x rfl),parity]

theorem one_less (b : Live x a n p d m y) (r : Reach d p (m+t) N)
    (pos : 1 ≤ t) (same : k%2^(widthAt d (m+t)-1)=x%2^(widthAt d (m+t)-1)) :
    watch k a d m y t=.divided ↔ watch x a d m y t=.divided := by
  induction t generalizing m y with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      rw [width_next _ b.pos,show widthAt d m+2-1=widthAt d m+1 by omega] at same
      exact one_bit b r same
    | succ t =>
      have here := r.earlier (by omega : m ≤ m+(t+1+1))
      have price := r.earlier (by omega : m+1 ≤ m+(t+1+1))
      have cap : widthAt d (m+1) ≤ widthAt d (m+(t+1+1))-1 := by unfold widthAt;omega
      have pair := (b.band here).pair price (trim cap same)
      conv_rhs => rw [watch]
      rw [watch,pair]
      dsimp only
      rw [show m+(t+1+1)=m+1+(t+1) by omega] at r same
      split
      · rename_i move
        exact ih (b.left move) r (by omega) same
      split
      · rename_i move
        exact ih (b.right move) r (by omega) same
      rfl

def readWidth (t : ℕ) := width t-1

theorem edge_equal (old : 1 ≤ t) (cap : t≤38) (entry : x%128=59 ∨ x%128=78)
    (same : k%2^readWidth t=x%2^readWidth t) :
    path k t=.divided ↔ path x t=.divided := by
  have tr : Transfer x 10 4 3 7 := ten.mpr entry
  have r := reach_of_lt tr (by unfold baseOrder;omega : baseOrder 7 3+3*(1+t)<2^7)
  exact one_less (initial tr _ rfl) r old (by
    rw [show widthAt 7 (1+t)-1=readWidth t by unfold readWidth width widthAt;omega]
    exact same)

open scoped Classical
def short (t : ℕ) := (range (2^readWidth t)).filter fun s => both s t

theorem short_iff (old : 1 ≤ t) (cap : t≤38) :
    s%2^readWidth t ∈ short t ↔ both s t := by
  have small := Nat.mod_lt s (Nat.two_pow_pos (readWidth t))
  have low : s%2^readWidth t%128=s%128 :=
    Nat.mod_mod_of_dvd _ (show 2^7 ∣ 2^readWidth t from pow_dvd_pow _ (by
      unfold readWidth width;omega))
  have eq : s%2^readWidth t ≡ s [MOD 2^readWidth t] := by rw [Nat.ModEq,Nat.mod_mod]
  rw [short,mem_filter,mem_range,and_iff_right small,both,low,both]
  apply and_congr_right
  intro h
  exact and_congr (edge_equal old cap (Or.inr (by omega)) (eq.add_right 31))
    (edge_equal old cap (Or.inl (by omega)) (eq.add_right 12))

theorem short_small (mem : s ∈ short t) : s<2^readWidth t :=
  mem_range.mp (mem_filter.mp mem).1

theorem expand_short (old : 2 ≤ t) (cap : t ≤ 38) :
    RunMass.before (2^width t) (readWidth t) (short t)=clear t := by
    ext k
    rw [RunMass.before,mem_filter,mem_range,short_iff (by omega) cap]
    by_cases small : k<2^width t
    · have h := clear_iff (s:=k) old cap
      rw [Nat.mod_eq_of_lt small] at h
      exact (and_iff_right small).trans h.symm
    exact iff_of_false (fun z => small z.1) (fun z => small (pool_small (clear_subset t z)))

theorem short_card (old : 2 ≤ t) (cap : t ≤ 38) : (clear t).card=2*(short t).card := by
  rw [← expand_short old cap,show 2^width t=2^readWidth t*2 by
    rw [← pow_succ,show readWidth t+1=width t by unfold readWidth width;omega],
    RunMass.period (fun _ h => short_small h)]

end Stripes.Duo

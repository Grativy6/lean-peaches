import FlatRows
import WeightedBound
namespace Window.Narrow
open Window.K Window.Warning Window.Cover Finset

def Mixed (k d r : ℕ) :=
  ∃ x y : ℕ, x%2^d=r ∧ y%2^d=r ∧ zeros k x < zeros k y

theorem norm_iff (b n : ℕ) :
    ‖(n : ℚ_[2])‖ ≤ (2:ℝ)^(-(b:ℤ)) ↔ 2^b ∣ n := by
  have h := same_digits 0 n b
  rw [Nat.cast_zero,sub_zero] at h
  exact h.symm.trans ⟨fun e => Nat.modEq_zero_iff_dvd.mp e.symm,
    fun e => (Nat.modEq_zero_iff_dvd.mpr e).symm⟩

theorem reversal {k x y : ℕ} (h : zeros k x < zeros k y) :
    ‖(total k).eval (y : ℚ_[2])‖ < ‖(total k).eval (x : ℚ_[2])‖ := by
  rw [total_count,total_count]
  have low := (norm_iff (zeros k x+1) _).mpr
    (under_iff.mp (show zeros k x+1≤zeros k y from h))
  have high := not_le.mp (mt (norm_iff _ _).mp (depth k x).2)
  exact low.trans_lt high

-- In fact this works across any pairwise separated family of binary
-- classes. The screen below only needs the fixed depth instance.
theorem separated_bound {k : ℕ} (s : Finset End)
    (mix : ∀ a ∈ s, Mixed k a.1 a.2)
    (disjoint : ∀ a∈s, ∀ b∈s, a≠b → ∀ n : ℕ, Fits a n → ¬ Fits b n) :
    s.card≤k := by
  have pick (a : End) : ∃ x y : ℕ, a∈s → Fits a x ∧ Fits a y ∧ zeros k x<zeros k y := by
    by_cases mem : a∈s
    · obtain ⟨x,y,h⟩ := mix a mem
      exact ⟨x,y,fun _ => h⟩
    · exact ⟨0,0,fun h => (mem h).elim⟩
  choose x y good using pick
  have inj : Set.InjOn (fun a => (y a : ℚ_[2])) s := by
    intro a ha b hb eq
    change (y a:ℚ_[2])=y b at eq
    have same : y a=y b := by exact_mod_cast eq
    exact by_contra fun ne => disjoint a ha b hb ne _ (good _ ha).2.1 (same.symm ▸ (good _ hb).2.1)
  apply le_trans _ (total_degree k)
  apply mixed_bound s _ (fun a => (x a : ℚ_[2])) inj
  · intro a ha b hb
    obtain ⟨ne,mem⟩ := mem_erase.mp hb
    obtain ⟨u,v,_⟩ := good _ ha
    apply nearer _ _ _ a.1 (Eq.trans v (Eq.symm u))
    intro close
    have f := close.of_dvd (Nat.pow_dvd_pow _ (Nat.le_succ _))
    exact disjoint b mem a ha ne _ (good _ mem).2.1 (Eq.trans f.symm v)
  · exact fun a ha => reversal (good a ha).2.2

theorem width {k d : ℕ} (s : Finset ℕ) (mix : ∀ r∈s, Mixed k d r) : s.card ≤ k := by
  let pack := fun r : ℕ => (d,r)
  rw [←card_image_of_injective s (show Function.Injective pack from fun _ _ h => congrArg Prod.snd h)]
  apply separated_bound
  · intro a ha
    obtain ⟨r,h,rfl⟩ := mem_image.mp ha
    exact mix _ h
  · intro a ha b hb ne n u v
    obtain ⟨r,_,rfl⟩ := mem_image.mp ha
    obtain ⟨q,_,rfl⟩ := mem_image.mp hb
    exact ne (congrArg pack (Eq.trans (Eq.symm u) v))

theorem lower {k d r : ℕ} (h : Mixed k d r) : r<2^d := by
  obtain ⟨x,_,e,_,_⟩ := h
  exact e ▸ Nat.mod_lt x (Nat.two_pow_pos _)

theorem parent {k d r : ℕ} (h : Mixed k (d+1) r) : Mixed k d (r%2^d) := by
  obtain ⟨x,y,a,b,e⟩ := h
  have dv := Nat.pow_dvd_pow 2 (Nat.le_succ d)
  exact ⟨x,y,by rw [←a,Nat.mod_mod_of_dvd _ dv],by rw [←b,Nat.mod_mod_of_dvd _ dv],e⟩

theorem hit_mixed {n k d : ℕ} (hk : 0<k) (hit : Extra n k) (lo : 2^d≤n) :
    Mixed k d (n%2^d) := by
  have h := Nat.mod_lt n (Nat.two_pow_pos d)
  exact ⟨n%2^d,n,Nat.mod_mod _ _,rfl,strict_depth hk (h.trans_le lo) hit⟩

end Window.Narrow

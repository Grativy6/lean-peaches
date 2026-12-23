import MustKeep

namespace Window.Delay
open Window.K Window.Warning

theorem halfway_safe {k : ℕ} {a b : Clock} (x : Valid k a) (y : Valid k b) :
    disagrees k (2*k+1) a b=false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [disagrees,decide_eq_true_eq] at bad
  obtain ⟨l,r,ne⟩ := bad
  have p := (odd_half k).1
  have ax := clock_reading x.1 x.2.1 x.2.2 (Nat.mod_modEq _ _).symm l (by omega : k≤2*k) p
  have bz := clock_reading y.1 y.2.1 y.2.2 (Nat.mod_modEq _ _).symm r (by omega : k≤2*k) p
  exact ne ((ax.of_dvd (Nat.gcd_dvd_left _ _)).trans (bz.of_dvd (Nat.gcd_dvd_right _ _)).symm)

theorem next_size {k : ℕ} (pos : 0<k) :
    2^(2*k) < ways (2*k+2) k ∧ ways (2*k+2) k < 2^(2*k+1) := by
  constructor
  · rw [←(odd_half _).1]
    exact grows _ _ pos
  have a := complementary k (k+1)
  rw [show k+(k+1)+1=2*k+2 by omega,increment,Window.Difference.to_choose,
    show 2^(2*k+2)=2^(2*k+1)*2 by rw [←pow_succ]] at a
  have := Nat.choose_pos (show k+1≤2*k+2 by omega)
  omega

theorem next_miss {k : ℕ} (pos : 0<k) : ¬Extra (2*k+2) k := by
  intro hit
  obtain ⟨_,b,p⟩ := (power_iff _ _).mp hit
  have ⟨a,c⟩ := next_size pos
  rw [p] at a c
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp a
  have l := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp c
  omega

theorem paired_half {k : ℕ} (lo : 2≤k) {t : ℕ} (smooth : k+1 ∣ k.factorial^t) :
    Twin k (2*k+1) := by
  refine ⟨by omega,1+(t+t),?_⟩
  rw [show 2*k+1+1=2*(k+1) by omega,show 2*k+1-k=k+1 by omega,
    mul_assoc,pow_add,pow_one,pow_add]
  exact mul_dvd_mul (Nat.dvd_factorial (by decide) lo) (mul_dvd_mul smooth smooth)

theorem odd_pair {k : ℕ} (lo : 3≤k) (odd : Odd k) : Twin k (2*k+1) := by
  apply paired_half (t:=2) (by omega)
  obtain ⟨m,rfl⟩ := odd
  rw [show 2*m+1+1=2*(m+1) by omega,sq]
  exact mul_dvd_mul (Nat.dvd_factorial (by decide) (by omega)) (Nat.dvd_factorial (by omega) (by omega))

def conflicts (k n : ℕ) : {x : Clock // Valid k x} → {x : Clock // Valid k x} → Bool :=
  fun a b => disagrees k n a.val b.val

theorem same_record {k : ℕ} (lo : 3≤k) (odd : Odd k) :
    conflicts k (2*k+1)=conflicts k (2*k+2) := by
  funext a b
  exact simultaneous_step (odd_pair lo odd) a.property b.property

theorem no_conflict {k : ℕ} (lo : 3≤k) (odd : Odd k) {cs : List Clock} (v : Checked k cs) :
    reject k (2*k+1) cs=false ∧ reject k (2*k+2) cs=false := by
  have clean : reject k (2*k+1) cs=false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨a,m,h⟩ := List.any_eq_true.mp bad
    obtain ⟨b,n,e⟩ := List.any_eq_true.mp h
    rw [halfway_safe (v _ m) (v _ n)] at e
    contradiction
  exact ⟨clean,(same_conflicts (odd_pair lo odd) v).symm.trans clean⟩

-- Even the answers to every valid pairwise question together lose the
-- distinction between an actual hit and the very next row.
theorem no_reader {k : ℕ} (lo : 3≤k) (odd : Odd k) :
    ¬∃ f : ({x : Clock // Valid k x} → {x : Clock // Valid k x} → Bool) → Prop,
       ∀ n, (n=2*k+1 ∨ n=2*k+2) → (f (conflicts k n) ↔ Extra n k) := by
  rintro ⟨f,h⟩
  have w := (h _ (.inl rfl)).mpr (halfway k)
  rw [same_record lo odd] at w
  exact next_miss (by omega : 0<k) ((h _ (.inr rfl)).mp w)

theorem last_bit {k n : ℕ} (pos : 0<k) (nearby : n=2*k+1 ∨ n=2*k+2) :
    Extra n k ↔ n%2=1 := by
  rcases nearby with rfl|rfl
  · exact iff_of_true (halfway k) (by omega)
  · exact iff_of_false (next_miss pos) (by omega)

end Window.Delay

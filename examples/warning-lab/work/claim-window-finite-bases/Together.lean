import BinaryRoom
namespace Window.Menu
open Window.Growing Window.Binary Window.K Window.Warning

/-- Actual rows may increase. A finer observation must keep both the
    previously visible row ending and the same target count. -/
structure History (m k y : ℕ) (f : ℕ → ℕ) : Prop where
  big : ∀ d, k<f d
  grows : StrictMono f
  keeps : ∀ {d j}, d≤j → f j ≡ f d [MOD m^d]
  matchesCount : ∀ d, ways (f d) k ≡ y [MOD m^d]

namespace Room
variable {k a p d j y s extra x z : ℕ} (r : Room k a p)

def Fits (s extra y d x : ℕ) :=
  x ≡ binary k y (extra+s*d) [MOD 2^(k.log2+(extra+s*d))] ∧
  x ≡ r.row y d [MOD oddTail k.factorial*p^d]

theorem unbounded (odd : Odd p) (s extra y d floor : ℕ) :
    ∃ n>floor, r.Fits s extra y d n := by
  let L := 2^(k.log2+(extra+s*d))
  let R := oddTail k.factorial*p^d
  have right : Odd R := (tail_odd _).mul odd.pow
  have cop : Nat.Coprime L R := (Nat.coprime_two_left.mpr right).pow_left _
  obtain ⟨n,l,h⟩ := Nat.chineseRemainder cop (binary k y (extra+s*d)) (r.row y d)
  have t : n+L*R*(floor+1) ≡ n [MOD L*R] := Nat.add_mul_mod_self_left _ _ _
  have g : floor+1≤L*R*(floor+1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.two_pow_pos _) right.pos)
  exact ⟨_,by exact Nat.lt_of_succ_le (g.trans (Nat.le_add_left _ _)),
    (t.of_dvd (dvd_mul_right _ _)).trans l,(t.of_dvd (dvd_mul_left _ _)).trans h⟩

theorem together {n i : ℕ} (odd : Odd p)
    (l : n ≡ i [MOD 2^(s*d)]) (h : n ≡ i [MOD p^d]) :
    n ≡ i [MOD (2^s*p)^d] := by
  rw [mul_pow,←pow_mul]
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (((Nat.coprime_two_left.mpr odd).pow_left _).pow_right _)).mp ⟨l,h⟩

theorem Fits.binary_ok {r : Room k a p} (h : r.Fits s extra y d x) (hk : 0<k) :
    ways x k ≡ y [MOD 2^(extra+s*d)] :=
  (transports hk h.1).trans (binary_hit hk _ _)

theorem Fits.exact {r : Room k a p} (h : r.Fits s extra y d x)
    (hk : 0<k) (odd : Odd p) (good : y ≡ ways a k [MOD r.fee]) :
    ways x k ≡ y [MOD (2^s*p)^d] :=
  together odd ((h.binary_ok hk).of_dvd (Nat.pow_dvd_pow 2 (Nat.le_add_left _ _)))
    ((off_binary odd h.2).trans (r.hits good d))

theorem Fits.coherent {r : Room k a p} (f : r.Fits s extra y j x)
    (g : r.Fits s extra y d z) (hk : 0<k) (odd : Odd p) (le : d≤j) :
    x ≡ z [MOD (2^s*p)^d] := by
  have h := Nat.add_le_add_left (Nat.mul_le_mul_left s le) extra
  have b := f.1.of_dvd (Nat.pow_dvd_pow 2 (Nat.add_le_add_left h k.log2))
  have l := (b.trans (binary_agrees hk y h)).trans g.1.symm
  have w := (f.2.of_dvd (dvd_trans (pow_dvd_pow p le)
    (dvd_mul_left _ _))).trans (r.agrees le y)
  exact together odd (l.of_dvd (Nat.pow_dvd_pow _ (by omega)))
    (w.trans (g.2.of_dvd (dvd_mul_left _ _)).symm)

theorem sequence (hk : 0<k) (odd : Odd p) (s extra y : ℕ)
    (good : y ≡ ways a k [MOD r.fee]) (lower : ℕ → ℕ) :
    ∃ f, History (2^s*p) k y f ∧ ∀ d, lower d<f d ∧ r.Fits s extra y d (f d) := by
  choose pick hp witness using r.unbounded odd s extra y
  let f : ℕ → ℕ := Nat.rec (pick 0 (k+lower 0)) (fun d n => pick (d+1) (k+lower (d+1)+n))
  have start : f 0=pick 0 (k+lower 0) := rfl
  have more (d : ℕ) : f (d+1)=pick (d+1) (k+lower (d+1)+f d) := rfl
  have sizes (d : ℕ) : k+lower d<f d ∧ r.Fits s extra y d (f d) := by
    cases d with
    | zero => rw [start];exact ⟨hp _ _,witness _ _⟩
    | succ d =>
      rw [more]
      exact ⟨lt_of_le_of_lt (Nat.le_add_right _ _) (hp _ _),witness _ _⟩
  refine ⟨f,⟨fun d => lt_of_le_of_lt (Nat.le_add_right _ _) (sizes d).1,
    strictMono_nat_of_lt_succ ?_,fun {_ _} h =>
      (sizes _).2.coherent (sizes _).2 hk odd h,fun _ => (sizes _).2.exact hk odd good⟩,
    fun d => ⟨lt_of_le_of_lt (Nat.le_add_left _ _) (sizes d).1,(sizes d).2⟩⟩
  intro d
  rw [more]
  exact lt_of_le_of_lt (Nat.le_add_left _ _) (hp _ _)

end Room
end Window.Menu

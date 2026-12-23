import LastFork
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {k n b y a d : ℕ} {tree : Tree}

/-- The length of this list is independent of the requested depth. -/
def addresses : Tree → ℕ
  | .branch l r => addresses l+addresses r
  | .live .. => 1
  | .fixed .. => 0

/-- Count cover matches, keeping duplicate addresses if any. -/
def matchesAt (k b y n : ℕ) : Tree → ℕ → ℕ
  | .branch l r, d => matchesAt k b y n l (d+1) + matchesAt k b y n r (d+1)
  | .live i h _ _, d =>
    if n≡follow k i d h y (b-h) [MOD 2^(d+(b-h))] then 1 else 0
  | .fixed .., _ => 0

theorem exact_list (V : Valid k tree a d) (lt : a<2^d) (le : start tree≤b)
    (low : 2^start tree ∣ y) (n : ℕ) :
    matchesAt k b y n tree d =
      if n≡a [MOD 2^d] ∧ ways n k≡y [MOD 2^b] then 1 else 0 := by
  induction tree generalizing a d with
  | branch l r il ir =>
    rw [Valid] at V
    rw [start_split] at low le
    rw [max_le_iff] at le
    rw [matchesAt,il V.1 (by rw [pow_succ];omega) le.1
        (dvd_trans (Nat.pow_dvd_pow _ (le_max_left _ _)) low),
      ir V.2 (by rw [pow_succ];omega) le.2
        (dvd_trans (Nat.pow_dvd_pow _ (le_max_right _ _)) low)]
    have dis (u : n≡a [MOD 2^(d+1)]) (v : n≡a+2^d [MOD 2^(d+1)]) :=
      (first_new a d).2 (u.symm.trans v)
    simp only [cut lt n]
    split_ifs <;> first | rfl | tauto
  | live i h e t =>
    rw [Valid] at V
    rw [start,liveStart,gone,max_eq_left (Nat.zero_le _)] at low le
    have same : n≡a [MOD 2^d] ↔ n≡i [MOD 2^d] :=
      ⟨fun f => f.trans V.1.symm,fun f => f.trans V.1⟩
    have use := V.2.unique low (b-h) n
    rw [Nat.add_sub_of_le le] at use
    simp only [matchesAt,same,use]
  | fixed h e t =>
    rw [Valid] at V
    rw [start,liveStart,gone,max_eq_right (Nat.zero_le _)] at low le
    rw [matchesAt]
    have no : ¬(n≡a [MOD 2^d] ∧ ways n k≡y [MOD 2^b]) := by
      rintro ⟨U,W⟩
      exact (V U).2 (Nat.modEq_zero_iff_dvd.mp
        ((W.of_dvd (Nat.pow_dvd_pow _ le)).trans (Nat.modEq_zero_iff_dvd.mpr low)))
    rw [ite_eq_right no]

theorem matching (V : Valid k tree 0 0) (le : start tree≤b)
    (low : 2^start tree ∣ y) (n : ℕ) :
    matchesAt k b y n tree 0=1 ↔ ways n k≡y [MOD 2^b] := by
  rw [exact_list V (by decide) le low]
  have a : n≡0 [MOD 2^0] := by simp [Nat.ModEq,Nat.mod_one]
  simp only [and_iff_right a]
  split <;> tauto

theorem required (V : Valid k tree 0 0) (le : start tree≤2*k) (n : ℕ) (hit : Extra n k) :
    matchesAt k (2*k) 0 n tree 0=1 := by
  rw [matching V le (dvd_zero _),Nat.modEq_zero_iff_dvd]
  exact Warning.halfway_divides _ _ hit

end Window.Spill

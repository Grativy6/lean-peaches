import OneFlag

/- Online aggregate credits. A true event makes w i units of final
   credit available now. Only irrevocable deposits are permitted.
   A false event cannot change earlier deposits. Every Boolean history
   is admissible. The public report is the final credit alone. -/
noncomputable section
namespace Online

abbrev History := List Bool
abbrev Policy := History → ℝ
abbrev Profile := ℕ → ℝ
def hits (h : History) := h.count true

structure Valid (n : ℕ) (w : Profile) (p : Policy) : Prop where
  empty : p [] = 0
  pass : ∀ h, h.length < n → p (h ++ [false]) = p h
  gain : ∀ h, h.length < n → 0 ≤ p (h ++ [true]) - p h ∧
    p (h ++ [true]) - p h ≤ w h.length

def reports (n : ℕ) (F : Profile) (p : Policy) :=
  ∀ h, h.length = n → p h = F (hits h)
def possible (n : ℕ) (w F : Profile) := ∃ p, Valid n w p ∧ reports n F p

def delta (F : Profile) (j : ℕ) := F (j+1) - F j
def fits (n : ℕ) (w F : Profile) :=
  F 0 = 0 ∧ ∀ i, i < n → ∀ j, j ≤ i → 0 ≤ delta F j ∧ delta F j ≤ w i

theorem hits_bound (h : History) : hits h ≤ h.length :=
  List.count_le_length

theorem pass_hits (h : History) : hits (h ++ [false]) = hits h := by
  simp [hits,List.count_append]

theorem true_hits (h : History) : hits (h ++ [true]) = hits h + 1 := by
  simp [hits,List.count_append]

def prefixOf (i j : ℕ) : History :=
  List.replicate j true ++ List.replicate (i-j) false

theorem length_of {i j : ℕ} (h : j ≤ i) : (prefixOf i j).length = i := by
  simp [prefixOf]
  omega

theorem hits_of (i j : ℕ) : hits (prefixOf i j) = j := by
  simp [prefixOf,hits,List.count_append,List.count_replicate]

/-- Append only false events. The balance cannot change, so the
    terminal privacy requirement already determines the prefix credit. -/
theorem determined {n : ℕ} {w F : Profile} {p : Policy}
    (v : Valid n w p) (s : reports n F p) (h : History) (l : h.length ≤ n) :
    p h = F (hits h) := by
  suffices a : ∀ k (x : History), x.length+k=n → p x = F (hits x) by
    exact a (n-h.length) h (by omega)
  intro k
  induction k with
  | zero => intro x e; exact s x (by omega)
  | succ k ih =>
    intro x e
    have r := ih (x++[false]) (by simp;omega)
    rwa [pass_hits,v.pass x (by omega)] at r

theorem marginal {n i j : ℕ} {w F : Profile} {p : Policy}
    (v : Valid n w p) (s : reports n F p) (lo : j ≤ i) (hi : i < n) :
    0 ≤ delta F j ∧ delta F j ≤ w i := by
  have l := length_of lo
  have u := v.gain (prefixOf i j) (by omega)
  rw [determined v s _ (by simp [l];omega),determined v s _ (by omega),
    true_hits,hits_of,l] at u
  exact u

theorem criterion (n : ℕ) (w F : Profile) :
    possible n w F ↔ fits n w F := by
  constructor
  · rintro ⟨p,v,s⟩
    have l := determined v s [] (by simp)
    exact ⟨l.symm.trans v.empty,fun _ hi _ lo => marginal v s lo hi⟩
  · rintro ⟨base,bound⟩
    refine ⟨fun h => F (hits h),⟨base,fun h _ => ?_,fun h e => ?_⟩,fun _ _ => rfl⟩
    · rw [pass_hits]
    · rw [true_hits]
      exact bound _ e _ (hits_bound h)

/-- Minimum of the inclusive block from j to j+k. -/
def low (w : Profile) (j : ℕ) : ℕ → ℝ
  | 0 => w j
  | k+1 => min (low w j k) (w (j+k+1))

theorem below_low {w : Profile} {j k : ℕ} {x : ℝ} :
    x ≤ low w j k ↔ ∀ i, j ≤ i → i ≤ j+k → x ≤ w i := by
  induction k with
  | zero =>
    simp only [low,Nat.add_zero]
    exact ⟨fun p i l u => by rw [le_antisymm u l];exact p,fun h => h _ le_rfl le_rfl⟩
  | succ k ih =>
    rw [low,le_min_iff,ih]
    constructor
    · rintro ⟨p,q⟩ i l u
      rcases le_or_gt i (j+k) with e|e
      · exact p i l e
      · rwa [show i=j+k+1 by omega]
    · intro h
      exact ⟨fun i a b => h i a (by omega),h _ (by omega) (by omega)⟩

def allowance (n : ℕ) (w : Profile) (j : ℕ) := low w j (n-1-j)

theorem suffix {n j : ℕ} (w : Profile) (hj : j < n) {x : ℝ} :
    x ≤ allowance n w j ↔ ∀ i, j ≤ i → i < n → x ≤ w i := by
  rw [allowance,below_low]
  exact ⟨fun p i l u => p i l (by omega),fun p i l u => p i l (by omega)⟩

theorem local_iff (n : ℕ) (w F : Profile) :
    possible n w F ↔ F 0 = 0 ∧
      ∀ j, j < n → 0 ≤ delta F j ∧ delta F j ≤ allowance n w j := by
  rw [criterion]
  constructor
  · rintro ⟨h,s⟩
    exact ⟨h,fun j l => ⟨(s j l j le_rfl).1,
      (suffix w l).mpr (fun i a b => (s i b j a).2)⟩⟩
  · rintro ⟨h,s⟩
    exact ⟨h,fun i l j u => ⟨(s j (by omega)).1,
      (suffix w (show j<n by omega)).mp (s j (by omega)).2 i u l⟩⟩

def optimum (n : ℕ) (w : Profile) : Profile
  | 0 => 0
  | j+1 => optimum n w j + allowance n w j

theorem increment (n : ℕ) (w : Profile) (j : ℕ) :
    delta (optimum n w) j = allowance n w j := by
  rw [delta,optimum]; ring

theorem deliver (n : ℕ) {w : Profile} (p : ∀ i, i<n → 0 ≤ w i) :
    possible n w (optimum n w) := by
  rw [local_iff]
  refine ⟨rfl,fun j l => ?_⟩
  rw [increment]
  exact ⟨(suffix w l).mpr (fun i _ u => p i u),le_rfl⟩

theorem cap {n : ℕ} {w F : Profile} (p : possible n w F)
    (k : ℕ) (l : k ≤ n) : F k ≤ optimum n w k := by
  obtain ⟨base,s⟩ := (local_iff _ _ _).mp p
  induction k with
  | zero => exact base.le
  | succ k ih =>
    rw [optimum]
    have h := (s k l).2
    unfold delta at h
    linarith [ih (by omega)]

theorem nondecreasing {n : ℕ} (w : Profile) {j k : ℕ} (u : j≤k) (v : k<n) :
    allowance n w j ≤ allowance n w k := by
  have e := (suffix w (show j<n by omega) (x:=allowance n w j)).mp le_rfl
  exact (suffix w v).mpr (fun i a b => e i (by omega) b)

end Online

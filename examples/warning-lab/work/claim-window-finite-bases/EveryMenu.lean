import Beyond

namespace Window.Menu
open Window.K Window.Warning

def product (B : Finset ℕ) := ∏ q ∈ B, q

structure Panel (B : Finset ℕ) : Prop where
  present : B.Nonempty
  valid : ∀ q∈B, 1<q

def Matches (B : Finset ℕ) (k b : ℕ) :=
  ∃ rows : ℕ → ℕ, ∀ m∈B, History m k (2^b) rows

def Passes (B : Finset ℕ) (k b : ℕ) :=
  ∀ d : ℕ, ∃ n>k, ∀ m∈B, ways n k ≡ 2^b [MOD m^d]

variable {m n y k a b : ℕ} {B : Finset ℕ} {f : ℕ → ℕ}

theorem divides {m : ℕ} (h : m∈B) : m∣product B := Finset.dvd_prod_of_mem _ h

theorem Panel.big (p : Panel B) : 1<product B := by
  obtain ⟨m,h⟩ := p.present
  have hi : 0<product B := Finset.prod_pos (fun q h => lt_trans Nat.one_pos (p.valid q h))
  exact (p.valid m h).trans_le (Nat.le_of_dvd hi (divides h))

theorem History.project (h : History n k y f) (div : m∣n) : History m k y f :=
  ⟨h.big,h.grows,fun {_ _} e => (h.keeps e).of_dvd (pow_dvd_pow_of_dvd div _),
    fun d => (h.matchesCount d).of_dvd (pow_dvd_pow_of_dvd div _)⟩

theorem matches_pass (p : Panel B) (h : Matches B k b) : Passes B k b := by
  obtain ⟨f,H⟩ := h
  obtain ⟨m,mem⟩ := p.present
  exact fun d => ⟨f d,(H m mem).big d,fun q e => (H q e).matchesCount _⟩

theorem allows_real (p : Panel B) (h : Realizes k b) : Matches B k b := by
  obtain ⟨i,g,e⟩ := h
  by_cases pos : 0<k
  · obtain ⟨t,_,all⟩ := progression pos (Nat.lt_trans Nat.one_pos p.big) g.le e
    have a : Copies (product B) k b := by simpa using all 0
    obtain ⟨f,seen,_⟩ := a (fun _ => 0)
    exact ⟨f,fun m mem => seen.project (divides mem)⟩
  rw [show k=0 by omega] at e ⊢
  rw [zero_limit] at e
  refine ⟨fun d => product B^d,fun m mem => History.project (n:=product B) ?_ (divides mem)⟩
  refine ⟨fun _ => Nat.pow_pos (Nat.lt_trans Nat.one_pos p.big),
    fun _ _ h => Nat.pow_lt_pow_right p.big h,?_,?_⟩
  · intro d j le
    exact Nat.ModEq.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow _ le))
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  · intro d
    rw [zero_limit,e]

/-- The exponent progression is fixed before the precision or growth
    request. All bases see the very same rows. -/
theorem no_finite_panel (p : Panel B) (hk : 2≤k) (hit : Realizes k b)
    (stride H : ℕ) (pos : 0<stride) :
    ∃ t>0, stride∣t ∧ ∀ j>0, H<b+t*j ∧ ¬Realizes k (b+t*j) ∧
      ∀ low : ℕ → ℕ, ∃ rows,
         (∀ m∈B, History m k (2^(b+t*j)) rows) ∧
         (∀ d, low d < rows d ∧ 2^(b+t*j) < ways (rows d) k ∧
            ways (rows d) k ≡ 2^(b+t*j) [MOD 2^(b+t*j+1)] ∧ ¬Extra (rows d) k) := by
  obtain ⟨n,h,e⟩ := hit
  obtain ⟨t,ht,div,all⟩ := beyond hk (Nat.lt_trans Nat.one_pos p.big) h.le e stride H pos
  refine ⟨t,ht,div,fun j g => ?_⟩
  obtain ⟨l,u,v⟩ := all j g
  refine ⟨l,u,fun low => ?_⟩
  obtain ⟨f,a,bnd⟩ := v low
  exact ⟨f,fun m mem => a.project (divides mem),bnd⟩

theorem false_along (p : Panel B) (hk : 2≤k) (H : ℕ) :
    ∃ t>0, ∀ j>0, H<2*k+t*j ∧ Matches B k (2*k+t*j) ∧ ¬Realizes k (2*k+t*j) := by
  obtain ⟨t,ht,_,all⟩ := no_finite_panel p hk
    (b:=2*k) ⟨2*k+1,by omega,(odd_half k).1⟩ 1 H (by decide)
  refine ⟨t,ht,fun j pos => ?_⟩
  obtain ⟨l,u,v⟩ := all j pos
  obtain ⟨f,W,_⟩ := v (fun _ => 0)
  exact ⟨l,⟨f,W⟩,u⟩

theorem exact_panel (p : Panel B) (k : ℕ) :
    (∀ b≥2*k, Matches B k b ↔ Realizes k b) ↔ k≤1 := by
  constructor
  · intro eq
    by_contra! high
    obtain ⟨t,_,a⟩ := false_along p high 0
    obtain ⟨_,matchAll,misses⟩ := a 1 (by decide)
    exact misses ((eq _ (Nat.le_add_right _ _)).mp matchAll)
  · intro low b big
    refine ⟨?_,allows_real p⟩
    obtain ⟨m,mem⟩ := p.present
    rintro ⟨f,g⟩
    exact (history_iff (p.valid m mem)).mpr low b big ⟨f,g _ mem⟩

theorem exact_fresh (p : Panel B) (k : ℕ) :
    (∀ b≥2*k, Passes B k b ↔ Realizes k b) ↔ k≤1 := by
  constructor
  · intro eq
    apply (exact_panel p k).mp
    exact fun b big => ⟨fun h => (eq b big).mp (matches_pass p h),allows_real p⟩
  · intro low b big
    obtain ⟨m,mem⟩ := p.present
    refine ⟨fun read => true_small (p.valid m mem) low b big ?_,
      fun r => matches_pass p (allows_real p r)⟩
    intro d
    obtain ⟨n,hi,s⟩ := read d
    exact ⟨n,hi,s _ mem⟩

end Window.Menu

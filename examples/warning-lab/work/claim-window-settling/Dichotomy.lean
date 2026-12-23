import Lower

/- A stream is a compatible sequence of public readings. It need not
   come from a single finite row, but the finite observations are exact.
   The target b is interpreted modulo 2^b throughout. -/
namespace Window.Settling
open Window.K Window.Warning Window.Samples Window.Cover Window.Census Window.Block Finset

def Stream (y : ℕ → ℕ) : Prop :=
  ∀ a b, a ≤ b → y a ≡ y b [MOD 2^a]

def Fixed (k : ℕ) (y : ℕ → ℕ) : Prop :=
  ∃ B c, 0 < B ∧ ∀ b ≥ B, ∀ x, y B ≡ x [MOD 2^B] → (rows k b x).card = c

def Passed (k : ℕ) (y : ℕ → ℕ) : Prop :=
  ∃ b c, 0<b ∧ forest k b (y b) = some c

def Bounded (k : ℕ) (y : ℕ → ℕ) : Prop :=
  ∃ c, ∀ b, 0<b → (rows k b (y b)).card ≤ c

def Below (k : ℕ) (y : ℕ → ℕ) : Prop :=
  ∃ b, 0<b ∧ (rows k b (y b)).card < line k b

theorem pass_fixed {k : ℕ} {y : ℕ → ℕ} (h : Passed k y) : Fixed k y := by
  obtain ⟨b,c,pos,p⟩ := h
  exact ⟨b,c,pos,fun t le x agree => whole p _ _ le agree⟩

theorem fixed_bounded {k : ℕ} {y : ℕ → ℕ} (stream : Stream y) (h : Fixed k y) :
    Bounded k y := by
  obtain ⟨B,c,_,flat⟩ := h
  refine ⟨max c (2^(k.log2+B)),?_⟩
  intro b _
  by_cases late : B ≤ b
  · exact (flat b late (y b) (stream _ _ late)).trans_le (le_max_left _ _)
  · have e : (rows k b (y b)).card ≤ 2^(k.log2+b) :=
      (card_filter_le _ _).trans_eq (card_range _)
    exact (e.trans (Nat.pow_le_pow_right (by decide) (by omega))).trans (le_max_right _ _)

theorem bounded_below {k : ℕ} {y : ℕ → ℕ} (h : Bounded k y) : Below k y := by
  obtain ⟨c,bound⟩ := h
  let b := 2*(c.log2+1)
  have p : 0 < b := by unfold b;omega
  refine ⟨b,p,(bound b p).trans_lt ?_⟩
  rw [line,show (b+1)/2=c.log2+1 by unfold b;omega]
  exact (Nat.lt_log2_self (n:=c)).trans_le (Nat.le_add_right _ _)

theorem below_pass {k : ℕ} {y : ℕ → ℕ} (hk : 0<k) (h : Below k y) : Passed k y := by
  obtain ⟨b,p,e⟩ := h
  rw [←now_exact] at e
  exact ⟨b,_,p,small_settles hk p e⟩

theorem bounded_iff_fixed {k : ℕ} {y : ℕ → ℕ} (hk : 0<k) (stream : Stream y) :
    Bounded k y ↔ Fixed k y :=
  ⟨fun h => pass_fixed (below_pass hk (bounded_below h)),fixed_bounded stream⟩

theorem passed_iff_fixed {k : ℕ} {y : ℕ → ℕ} (hk : 0<k) (stream : Stream y) :
    Passed k y ↔ Fixed k y :=
  ⟨pass_fixed,fun h => below_pass hk (bounded_below (fixed_bounded stream h))⟩

theorem below_iff_fixed {k : ℕ} {y : ℕ → ℕ} (hk : 0<k) (stream : Stream y) :
    Below k y ↔ Fixed k y :=
  ⟨fun h => pass_fixed (below_pass hk h),fun h => bounded_below (fixed_bounded stream h)⟩

theorem dichotomy {k : ℕ} {y : ℕ → ℕ} (hk : 0<k) (stream : Stream y) :
    ¬Fixed k y ↔ ∀ b, 0<b → line k b ≤ (rows k b (y b)).card := by
  rw [←below_iff_fixed hk stream,Below]
  push Not
  rfl

theorem fixed_at {k b y : ℕ} (hk : 0<k) (p : 0<b) (h : now k b y < line k b) :
    ∀ t ≥ b, ∀ z, y ≡ z [MOD 2^b] → (rows k t z).card = now k b y :=
  fun _ l _ e => whole (small_settles hk p h) _ _ l e

theorem settled_iff (k : ℕ) (hk : 0<k) :
    (∃ J c, Settled k J c) ↔ ∃ b, 0<b ∧ now k b 0 < line k b := by
  have coh : Stream (fun _ => 0) := fun _ _ _ => Nat.ModEq.refl _
  constructor
  · rintro ⟨j,c,pos,h,_⟩
    have flat : Fixed k (fun _ => 0) :=
      ⟨j,c,pos,fun b le x e => h b le x (Nat.modEq_zero_iff_dvd.mp e.symm)⟩
    obtain ⟨b,p,lt⟩ := (below_iff_fixed hk coh).mpr flat
    exact ⟨b,p,by rwa [now_exact]⟩
  · rintro ⟨b,p,lt⟩
    classical
    let c := now k b 0
    have ex : ∃ j, 0<j ∧ Flat k j j c := by
      exact ⟨b,p,fun t le z e => fixed_at hk p lt t le z (Nat.modEq_zero_iff_dvd.mpr e).symm⟩
    obtain ⟨pos,flat⟩ := Nat.find_spec ex
    exact ⟨_,c,pos,flat,fun i hi small h => Nat.find_min ex small ⟨hi,h⟩⟩

end Window.Settling

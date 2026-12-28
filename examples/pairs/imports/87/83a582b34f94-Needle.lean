import ProofBytes

namespace Endings
open Window.Slots Window.Warning

def separatesByte (k m : ℕ) : Prop :=
  ∀ a b, candidates k a → candidates k b → m &&& a = m &&& b → a=b

def complete (xs : List ℕ) (m : ℕ) :=
  decide (xs.map (fun a => m &&& a)).Nodup

theorem correct {k : ℕ} {xs : List ℕ} (same : ∀ a, candidates k a ↔ a ∈ xs)
    (apart : xs.Nodup) (m : ℕ) :
    separatesByte k m ↔ complete xs m = true := by
  rw [complete,decide_eq_true_eq,List.nodup_map_iff_inj_on apart]
  constructor
  · exact fun h a ha b hb => h a b ((same a).mpr ha) ((same b).mpr hb)
  · exact fun h a b ha hb => h a ((same a).mp ha) b ((same b).mp hb)

/-- A reading may keep any subset of the eight low positions. -/
def keeps (m core : ℕ) := (m &&& core) = core
instance (m c : ℕ) : Decidable (keeps m c) := by unfold keeps;infer_instance

def check (xs : List ℕ) (core : ℕ) :=
  (List.range 256).all fun m => complete xs m == decide (keeps m core)

theorem read {k core m : ℕ} {xs : List ℕ} (small : m<256)
    (same : ∀ a, candidates k a ↔ a ∈ xs) (apart : xs.Nodup)
    (computed : check xs core = true) : separatesByte k m ↔ keeps m core := by
  have ok := List.all_eq_true.mp computed m (List.mem_range.mpr small)
  rw [correct same apart,beq_iff_eq.mp ok,decide_eq_true_eq]

set_option maxHeartbeats 1400000 in
theorem all18 : check keys18 143 = true := by decide +kernel

set_option maxHeartbeats 1400000 in
theorem all20 : check keys20 175 = true := by decide +kernel

theorem mask18 {m : ℕ} (small : m<256) : separatesByte 18 m ↔ keeps m 143 :=
  read small exact18 (by decide +kernel) all18

theorem mask20 {m : ℕ} (small : m<256) : separatesByte 20 m ↔ keeps m 175 :=
  read small exact20 (by decide +kernel) all20

theorem identify {k m x y : ℕ} (h : separatesByte k m) (limited : Limited k 8)
    (hx : Extra x k) (hy : Extra y k) (nx : x≠2*k+1) (ny : y≠2*k+1)
    (eq : m &&& (x%256) = m &&& (y%256)) : x = y :=
  limited x y hx hy nx ny (h _ _ ⟨x,halfway_divides _ _ hx,rfl⟩
    ⟨y,halfway_divides _ _ hy,rfl⟩ eq)

end Endings

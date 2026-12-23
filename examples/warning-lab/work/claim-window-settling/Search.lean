import Witness
namespace Window.Settling
open Window.Cover Window.Census

inductive Verdict where
  | steady (depth count : ℕ)
  | growing (data : Evidence)
deriving Repr, DecidableEq

/-- One round checks a positive certificate and one proposed negative witness. -/
def probe (k y i : ℕ) : Option Verdict :=
  match forest k (i+1) y with
  | some c => some (.steady (i+1) c)
  | none =>
    match (Encodable.decode i : Option Evidence) with
    | none => none
    | some w => if Test k y w then some (.growing w) else none

def Valid (k y : ℕ) : Verdict → Prop
  | .steady t c => 0<t ∧ forest k t y = some c ∧
      ∀ b ≥ t, ∀ x, y ≡ x [MOD 2^t] → (rows k b x).card=c
  | .growing w => Test k y w ∧ ∀ b, 0<b → line k b ≤ (rows k b y).card

theorem probe_sound {k y i : ℕ} (hk : 0<k) {v : Verdict} (ok : probe k y i = some v) :
    Valid k y v := by
  unfold probe at ok
  split at ok
  · rename_i e
    cases ok
    exact ⟨Nat.succ_pos _,e,fun _ le _ h => whole e _ _ le h⟩
  split at ok
  · contradiction
  split at ok
  · rename_i h
    cases ok
    have fail := (evidence_iff _ _ hk).mp ⟨_,h⟩
    exact ⟨h,(dichotomy hk (fun _ _ _ => Nat.ModEq.refl _)).mp fail⟩
  · contradiction

theorem eventually_answers (k y : ℕ) (hk : 0<k) :
    ∃ i, (probe k y i).isSome = true := by
  have s : Stream (fun _ => y) := fun _ _ _ => Nat.ModEq.refl _
  by_cases e : Fixed k (fun _ => y)
  · obtain ⟨b,c,p,h⟩ := (passed_iff_fixed hk s).mpr e
    cases b with
    | zero => omega
    | succ b => exact ⟨b,by rw [probe,h];rfl⟩
  · obtain ⟨w,h⟩ := (evidence_iff k y hk).mpr e
    refine ⟨Encodable.encode w,?_⟩
    rw [probe]
    split
    · rfl
    · rw [Encodable.encodek]
      simp [h]

def Ahead (k y i : ℕ) := ∃ j, (probe k y (i+j)).isSome = true

noncomputable def remaining (k y i : ℕ) (h : Ahead k y i) := Nat.find h

theorem next_round (k y i : ℕ) (h : Ahead k y i) (fail : probe k y i = none) :
    Ahead k y (i+1) := by
  obtain ⟨j,hj⟩ := h
  cases j with
  | zero => simp [fail] at hj
  | succ j => exact ⟨j,by rw [Nat.add_right_comm i];exact hj⟩

theorem closer {k y i : ℕ} (h : Ahead k y i) (fail : probe k y i = none) :
    remaining k y (i+1) (next_round k y i h fail) < remaining k y i h := by
  let n := remaining k y i h
  have hit : (probe k y (i+n)).isSome = true := Nat.find_spec h
  have pos : 0<n := by
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le,Nat.add_zero,fail] at hit
    contradiction
  have next : (probe k y (i+1+(n-1))).isSome = true := by
    rwa [show i+1+(n-1)=i+n by omega]
  exact (Nat.find_min' (next_round k y i h fail) next).trans_lt (by change n-1<n;omega)

/-- No fixed fuel. The proof of termination is erased from the executable. -/
def seek (k y i : ℕ) (h : Ahead k y i) : Verdict :=
  match e : probe k y i with
  | some v => v
  | none => seek k y (i+1) (next_round k y i h e)
termination_by remaining k y i h
decreasing_by exact closer h (by assumption)

theorem seek_sound (k y i : ℕ) (hk : 0<k) (h : Ahead k y i) :
    Valid k y (seek k y i h) := by
  rw [seek]
  split
  · exact probe_sound hk (by assumption)
  · rename_i e
    exact seek_sound k y _ hk (next_round k y i h e)
termination_by remaining k y i h
decreasing_by exact closer h (by assumption)

def resolve (k y : ℕ) (hk : 0<k) : Verdict :=
  seek k y 0 (by unfold Ahead;simp only [Nat.zero_add];exact eventually_answers k y hk)

theorem resolution (k y : ℕ) (hk : 0<k) : Valid k y (resolve k y hk) :=
  seek_sound _ _ _ hk _

def stays (k y : ℕ) (hk : 0<k) : Bool :=
  match resolve k y hk with
  | .steady _ _ => true
  | .growing _ => false

theorem stays_iff (k y : ℕ) (hk : 0<k) :
    stays k y hk = true ↔ Fixed k (fun _ => y) := by
  have h := resolution k y hk
  unfold stays
  cases e : resolve k y hk with
  | steady b c =>
    rw [e,Valid] at h
    exact iff_of_true rfl ⟨_,_,h.1,h.2.2⟩
  | growing w =>
    rw [e,Valid] at h
    exact iff_of_false Bool.false_ne_true ((evidence_iff _ _ hk).mp ⟨_,h.1⟩)

theorem zero_decision (k : ℕ) (hk : 0<k) :
    stays k 0 hk = true ↔ ∃ J c, Settled k J c := by
  have s : Stream (fun _ => 0) := fun _ _ _ => Nat.ModEq.refl _
  rw [stays_iff,settled_iff _ hk,←below_iff_fixed hk s]
  simp only [Below,now_exact]

end Window.Settling

import StarLabels
import CountPetals

namespace WhichQuartet
open Layouts Candidates Inspect SmallMessages StarLabels EveryVoice CountPetals ThreeMarks PrivateLabels
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192


-- Readers already have pool u. Some x adds one complete, unmarked observer row.
def Possible (u : Nat) (r : Option Nat) (xs : List Nat) :=
  Minimum 4 xs ∧ pool xs=u ∧ ∀ x, r=some x → x∈xs

-- An arbitrary sender, including one that depends on the original seating order.
-- Only messages on possible inputs are required to fit in the alphabet.
def Fits (u : Nat) (r : Option Nat) (slots : Nat) :=
  ∃ send : List Nat → Nat, ∃ read : Nat → List Nat,
    ∀ xs, Possible u r xs → send xs < slots ∧ SameTeam xs (read (send xs))

def identify (xs : List Nat) : Code :=
  (pool xs, match xs with | x::y::_ => x &&& y | _ => 0)

theorem pool_law (xs ys : List Nat) (e : SameTeam xs ys) : pool xs=pool ys :=
  Nat.le_antisymm
    (Sunflower.shrink_law _ _ (PrivateLabels.monotone_law _ _ (fun x i => (e x).mp i)))
    (Sunflower.shrink_law _ _ (PrivateLabels.monotone_law _ _ (fun x i => (e x).mpr i)))

theorem source_law (u : Nat) (r : Option Nat) (t : Code) (i : t∈choices u r) :
    Possible u r (rows t) := by
  obtain ⟨k,e,a⟩ := (choices_law _ _ _).mp i
  obtain ⟨m,p,_⟩ := sound_law 4 t (List.all_eq_true.mp pass4_law t k)
  exact ⟨m,p.trans e,a⟩

theorem read_law (u : Nat) (r : Option Nat) (xs : List Nat) (a : Possible u r xs) :
    identify xs∈choices u r ∧ SameTeam xs (rows (identify xs)) := by
  obtain ⟨m,p,h⟩ := a
  obtain ⟨t,i,e⟩ := quartets_law.2.2.2.1 xs m
  have cert := List.all_eq_true.mp pass4_law t i
  have eq := (pool_law _ _ e).trans (sound_law 4 t cert).2.1
  have key : identify xs=t := by
    have nd := m.1.1
    have len := m.2.2.1
    rcases xs with _|⟨x,_|⟨y,ys⟩⟩
    · simp at len
    · simp at len
    have ne : x≠y := fun g => (List.nodup_cons.mp nd).1 (by simp [g])
    exact Prod.ext eq (CountPetals.identify_law 4 t cert x y
      ((e x).mp (by simp)) ((e y).mp (by simp)) ne)
  rw [key]
  exact ⟨(choices_law _ _ _).mpr ⟨i,eq.symm.trans p,fun x z => (e x).mp (h x z)⟩,e⟩

theorem budget_law (u : Nat) (r : Option Nat) (s : Nat) :
    Fits u r s ↔ (choices u r).length ≤ s := by
  constructor
  · rintro ⟨send,read,correct⟩
    apply capacity_law _ (SmallMessages.distinct_law u r) (fun t => send (rows t)) s
    · exact fun t i => (correct _ (source_law u r t i)).1
    · intro t q i j eq
      have a := (correct _ (source_law u r t i)).2
      have b := (correct _ (source_law u r q j)).2
      change send (rows t)=send (rows q) at eq
      rw [eq] at a
      exact quartets_law.2.2.2.2 t q ((choices_law _ _ _).mp i).1
        ((choices_law _ _ _).mp j).1 (fun x => (a x).trans (b x).symm)
  intro h
  refine ⟨fun xs => pos (identify xs) (choices u r),
    fun i => rows ((choices u r)[i]?.getD (0,0)),?_⟩
  intro xs a
  obtain ⟨i,e⟩ := read_law _ _ _ a
  obtain ⟨b,v⟩ := position_law _ _ i
  exact ⟨Nat.lt_of_lt_of_le b h,by dsimp only; rw [v]; exact e⟩

theorem bits_law (u b : Nat) : Fits u none (2^b) ↔ multiplicity u ≤ 2^b := by
  rw [budget_law,bare_law]

theorem five_law (u b : Nat) (h : multiplicity u=5) : Fits u none (2^b) ↔ 3 ≤ b := by
  rw [bits_law,h,width_law]

theorem one_law (u : Nat) (h : multiplicity u=1) : Fits u none (2^0) := by
  rw [bits_law,h]
  decide

theorem observer_law (u b x : Nat) (h : multiplicity u=5)
    (known : ∃ xs, Possible u (some x) xs) :
    Fits u (some x) (2^b) ↔ 1≤b := by
  obtain ⟨xs,p⟩ := known
  obtain ⟨i,e,_⟩ := (choices_law _ _ _).mp (read_law _ _ _ p).1
  have a := (choices_law _ _ _).mp (read_law _ _ _ p).1
  have d := local_law _ i ((congrArg multiplicity e).trans h) x (a.2.2 x rfl)
  rw [e] at d
  rw [budget_law,d,pair_law]

theorem fixed_law (u : Nat) (xs : List Nat) (p : Possible u none xs) :
    flag (identify xs) < 8 ∧
    SameTeam xs (rows ((back u (flag (identify xs))).getD (0,0))) := by
  obtain ⟨i,e⟩ := read_law _ _ _ p
  obtain ⟨j,u0,_⟩ := (choices_law _ _ _).mp i
  obtain ⟨b,h⟩ := decode_law _ j
  rw [u0] at h
  rw [h]
  exact ⟨b,e⟩

theorem all_pools_law (b : Nat) : (∀ u, Fits u none (2^b)) ↔ 3≤b := by
  constructor
  · intro h
    exact (five_law 447 b (by decide +kernel)).mp (h 447)
  intro h u
  refine ⟨fun xs => flag (identify xs),fun c => rows ((back u c).getD (0,0)),?_⟩
  intro xs p
  obtain ⟨bound,e⟩ := fixed_law u xs p
  exact ⟨Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (n:=2) (by decide) h),e⟩
end WhichQuartet

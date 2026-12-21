import Tick

/- A second writer advances its block index on changes only.
   It uses the very same physical sites as the turn-based writer.
   For each label the set of reachable final addresses is identical. -/
namespace Events
open Blocks Meter
variable {k n : Nat}

def changes (a : Fin k) : List (Fin k) → Nat
  | [] => 0
  | b::h => changes b h + if a=b then 0 else 1

theorem bounded (a : Fin k) (h : List (Fin k)) : changes a h ≤ h.length := by
  induction h generalizing a with
  | nil => exact Nat.le_refl _
  | cons b h ih =>
    rw [changes,List.length_cons]
    have := ih b
    split <;> omega

def device (B : Layout k n) : Device k n where
  out w := match w with
    | [] => 0
    | a::h => B.site (changes a h) a
  faithful a b h g p q e :=
    distinct B (i:=changes a h) (t:=changes b g)
      (Nat.le_trans (bounded a _) p) (Nat.le_trans (bounded b _) q) e
  up a h p := by
    cases h with
    | nil => exact Nat.zero_le _
    | cons b g =>
      have h := bounded b g
      rw [List.length_cons] at p
      change B.site (changes b g) b ≤ B.site (changes a (b::g)) a
      rw [changes]
      by_cases e : a=b
      · subst b
        simp
      rw [ite_eq_right e]
      exact ordered B (by omega) _ _
  still a h _ := by
    change B.site (changes a (a::h)) a=B.site (changes a h) a
    simp [changes]

def zigzag (hk : 2≤k) (a : Fin k) : Nat → List (Fin k)
  | 0 => []
  | t+1 => Counts.other hk a :: zigzag hk (Counts.other hk a) t

theorem zig (hk : 2≤k) (a : Fin k) (t : Nat) :
    (zigzag hk a t).length=t ∧ changes a (zigzag hk a t)=t := by
  induction t generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    obtain ⟨l,e⟩ := ih (Counts.other hk a)
    simp [zigzag,changes,l,e,(Counts.changes hk a).symm]

theorem same_set (hk : 2≤k) (B : Layout k n) (a : Fin k) (z : Nat) :
    final (device B) a z ↔ final (Print.device B) a z := by
  rw [Print.exact_sites,contains B a (Nat.le_refl _)]
  constructor
  · rintro ⟨g,l,e⟩
    exact ⟨_,Nat.le_trans (bounded a _) (Nat.le_of_eq l),e⟩
  · rintro ⟨t,l,e⟩
    obtain ⟨len,w⟩ := zig hk a t
    have eq : (device B).out (a::zigzag hk a t) = z := by
      change B.site (changes a (zigzag hk a t)) a=z
      rwa [w]
    rw [← eq]
    exact extend _ _ (by rwa [len])

theorem same_caps (hk : 2≤k) (B : Layout k n) (c : Fin k → Nat) :
    fits (device B) c ↔ fits (Print.device B) c := by
  simp only [fits,same_set hk]

theorem same_reader (hk : 2≤k) (B : Layout k n) (z : Nat) :
    read (device B) z = read (Print.device B) z := by
  by_cases p : ∃ a, final (device B) a z
  · obtain ⟨a,h⟩ := p
    rw [recovers _ h,recovers _ ((same_set hk B a z).mp h)]
  have q : ¬ ∃ a, final (Print.device B) a z := by simpa only [same_set hk] using p
  unfold Meter.read
  rw [dite_eq_right p,dite_eq_right q]

theorem repeat_same (a : Fin k) (r : Nat) (h : List (Fin k)) :
    changes a (List.replicate r a ++ h)=changes a h := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ,List.cons_append,changes,ite_eq_left rfl,ih,Nat.add_zero]

theorem all_equal (a : Fin k) (r : Nat) : changes a (List.replicate r a)=0 := by
  simpa [changes] using repeat_same a r []

theorem sample (hk : 2≤k) (a : Fin k) (n t : Nat) :
    changes a (Arrival.witness hk a n t) = if t=0 then 0 else 1 := by
  rw [Arrival.witness,repeat_same]
  cases t with
  | zero => rfl
  | succ t =>
    rw [List.replicate_succ,changes,all_equal,ite_eq_right (Counts.changes hk a).symm]
    rfl

theorem hides (hk : 2≤k) (B : Layout k n) (p : 0<n) (t : Nat) :
    (device B).out (B.edge 0 :: Arrival.witness hk (B.edge 0) n t)=B.site 0 (B.edge 0) := by
  change B.site (changes _ _) _ = _
  rw [sample]
  split
  · rfl
  exact B.contact 0 p

end Events

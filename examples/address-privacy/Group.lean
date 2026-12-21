import Exposure

/- What happens if only a chosen group negotiates a common cap?
   For groups of size two or more, only the number of members matters. -/
namespace Group
open Counts Meter Capacity Exposure
variable {k n : Nat}

def terms (n : Nat) (group : List (Fin k)) (c : Nat) (a : Fin k) :=
  if a ∈ group then c else n+1

theorem bill (n : Nat) {group : List (Fin k)} (nodup : group.Nodup) (c : Nat) :
    total (demand n (terms n group c)) = group.length * (n+1-c) := by
  induction group with
  | nil =>
    have e : ∀ a : Fin k, demand n (terms n [] c) a = 0 := by
      intro a
      simp [demand,terms]
    rw [zero e,List.length_nil,Nat.zero_mul]
  | cons a g ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nodup
    have eq : demand n (terms n (a::g) c) =
        fun x => demand n (terms n g c) x + one a (n+1-c) x := by
      funext x
      by_cases e : x=a
      · subst x
        simp [one,terms,demand,out]
      simp [one,terms,demand,e]
    rw [eq,plus,weight,ih rest,List.length_cons,Nat.succ_mul]

def served (D : Device k n) (group : List (Fin k)) (c : Nat) :=
  ∀ a ∈ group, limited D a c

theorem cost (hk : 2≤k) {D : Device k n} {g : List (Fin k)} {c}
    (nd : g.Nodup) (h : served D g c) :
    g.length*(n+1-c) ≤ n := by
  have pos : 0<k := by omega
  have v : ∀ x, demand n (terms n g c) x ≤ Turns.uses (found D pos).edge n x := by
    intro x
    by_cases e : x ∈ g
    · obtain ⟨slots,len,all⟩ := h x e
      have sub : Blocks.places (found D pos) x n ⊆ slots := fun z p => all z (forced D pos x p)
      have l := (Blocks.no_duplicates _ _ (Nat.le_refl n)).length_le_of_subset sub
      have w := Blocks.count (found D pos) x n
      simp only [terms,demand,ite_eq_left e]
      omega
    simp [terms,demand,e]
  have u := Counts.le v
  rwa [bill n nd,Turns.sum] at u

theorem given (hk : 2≤k) {n c} {g : List (Fin k)} (nd : g.Nodup)
    (people : 2 ≤ g.length) (room : g.length*(n+1-c) ≤ n) :
    ∃ D : Device k n, served D g c ∧ sized D (Compact.length k n) := by
  have ok : feasible n (terms n g c) := by
    refine ⟨by rwa [bill n nd],?_⟩
    intro a
    have m := Nat.mul_le_mul_right (n+1-c) people
    by_cases e : a ∈ g
    · simp only [demand,terms,ite_eq_left e]
      omega
    simp [demand,terms,e]
  obtain ⟨D,h,s⟩ := sufficiency hk ok
  refine ⟨D,?_,s⟩
  intro a e
  have p := h a
  rw [terms,ite_eq_left e] at p
  exact p

theorem exact_group (hk : 2≤k) (n c : Nat) {g : List (Fin k)} (nd : g.Nodup)
    (people : 2≤g.length) :
    (∃ D : Device k n, served D g c) ↔ worst g.length n ≤ c := by
  have e : g.length*(n+1-c) ≤ n ↔ worst g.length n ≤ c := by
    rw [Nat.mul_comm,← Nat.le_div_iff_mul_le (by omega),worst,
      Nat.sub_le_iff_le_add,Nat.sub_le_iff_le_add,Nat.add_comm _ c]
  constructor
  · rintro ⟨_,p⟩
    exact e.mp (cost hk nd p)
  · intro fit
    obtain ⟨D,u,_⟩ := given hk nd people (e.mpr fit)
    exact ⟨D,u⟩

theorem pair_exact (hk : 2≤k) (n c : Nat) {a b : Fin k} (ne : a ≠ b) :
    (∃ D : Device k n, limited D a c ∧ limited D b c) ↔ n+2 ≤ 2*c := by
  constructor
  · rintro ⟨D,p,q⟩
    have v : served D [a,b] c := by
      intro x e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl
      · exact p
      exact q
    have h := cost hk (by simp [ne]) v
    simp only [List.length_cons,List.length_nil] at h
    omega
  · intro h
    obtain ⟨D,p,q,_⟩ := Exposure.pair hk n a b ne c h
    exact ⟨D,p,q⟩

theorem parity (hk : 2≤k) (m : Nat) {a b : Fin k} (ne : a ≠ b) :
    (∃ D : Device k m, limited D a ((m+2)/2) ∧ limited D b ((m+2)/2)) ↔ m%2=0 := by
  rw [pair_exact hk m _ ne]
  omega

end Group

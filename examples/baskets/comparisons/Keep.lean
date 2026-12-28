import HeaderData

/- A mark names a module in conjunction with a short name. One fixed vector of
   marks must work through all extensions. Indices 1..101 are basket numbers.
   The extraction of the finite conflict table is checked separately. -/
namespace Kept
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

abbrev Plan := Nat → Nat
def ids (p : Nat) := List.range' 1 p
def stages := List.range' 7 95
def Edge (p i j : Nat) := decide (1 ≤ j ∧ j ≤ p) && (prior.getD j []).contains i
def Proper (c : Plan) (p : Nat) := ∀ i j, Edge p i j = true → c i ≠ c j
def Fits (c : Plan) (p k : Nat) := ∀ i, 1 ≤ i → i ≤ p → c i < k
abbrev Keeps (c : Plan) := (ids 7).map c = first7
def Owners (p : Nat) := (if p ≤ 34 then desk else exactGroup).filter (· ≤ p)
def price (p : Nat) := (Owners p).length
def enough (e p : Nat) := price p + if p = e then 1 else 0
def Via (e : Nat) (c : Plan) :=
  Proper c 101 ∧ Keeps c ∧ ∀ p, 7 ≤ p → p ≤ 101 → Fits c p (enough e p)
def Room (e : Nat) := ∃ c, Via e c
def stamp (v : List Nat) : Plan := fun i => v.getD i 0

def apart (r : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | i::xs => xs.all (r i) && apart r xs

theorem count {xs : List Nat} {c : Plan} {k : Nat} {r : Nat → Nat → Bool}
    (sound : ∀ i j, r i j = true → c i ≠ c j)
    (allPairs : apart r xs = true) (small : ∀ i ∈ xs, c i < k) : xs.length ≤ k := by
  have uniq : (xs.map c).Nodup := by
    clear small
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp allPairs
      rw [List.map_cons,List.nodup_cons]
      refine ⟨fun h => ?_, ih b⟩
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
      exact sound x y (List.all_eq_true.mp a y hy) eq.symm
  have sub : xs.map c ⊆ List.range k := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (small x hx)
  simpa using uniq.length_le_of_subset sub

theorem in_ids {p i : Nat} : i ∈ ids p ↔ 1 ≤ i ∧ i ≤ p := by
  simp only [ids,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · rintro ⟨_,_⟩
    exact ⟨i-1,by omega,by omega⟩

theorem in_stages {i : Nat} : i ∈ stages ↔ 7 ≤ i ∧ i ≤ 101 := by
  simp only [stages,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · rintro ⟨_,_⟩
    exact ⟨i-7,by omega,by omega⟩

def bench (r : Nat → Nat → Bool) (xs : List Nat) (p : Nat) :=
  apart r xs && xs.all (fun i => decide (1 ≤ i ∧ i ≤ p))

theorem lower {c : Plan} {p k : Nat} (lo : 7 ≤ p) (hi : p ≤ 101)
    (sep : Proper c p) (fit : Fits c p k) : price p ≤ k := by
  have all : stages.all (fun n => bench (Edge n) (Owners n) n) = true := by decide +kernel
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all p (in_stages.mpr ⟨lo,hi⟩))
  apply count sep a
  intro i hi'
  obtain ⟨x,y⟩ := of_decide_eq_true (List.all_eq_true.mp b i hi')
  exact fit i x y

def check (e : Nat) (c : Plan) :=
  ((ids 101).all fun j => (prior.getD j []).all fun i => decide (c i ≠ c j)) &&
  decide (Keeps c) &&
  (stages.all fun p => (ids p).all fun i => decide (c i < enough e p))

theorem accepted {e : Nat} {c : Plan} (h : check e c = true) : Via e c := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨d,f⟩ := Bool.and_eq_true_iff.mp a
  refine ⟨?_, of_decide_eq_true f, ?_⟩
  · intro i j he
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp he
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp d j (in_ids.mpr (of_decide_eq_true x))) i (List.contains_iff_mem.mp y))
  · intro p lo hi i l u
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp b p (in_stages.mpr ⟨lo,hi⟩)) i (in_ids.mpr ⟨l,u⟩))

theorem earlyFits : Via 8 (stamp early) := accepted (by decide +kernel)
theorem laterFits : Via 34 (stamp later) := accepted (by decide +kernel)

theorem restrict {c : Plan} {p : Nat} (h : p ≤ 101) (sep : Proper c 101) : Proper c p := by
  intro i j e
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨x,y⟩ := of_decide_eq_true a
  exact sep i j (Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨x,Nat.le_trans y h⟩,b⟩)

theorem single {p k : Nat} (lo : 7 ≤ p) (hi : p ≤ 101) :
    (∃ c, Proper c p ∧ Keeps c ∧ Fits c p k) ↔ price p ≤ k := by
  constructor
  · rintro ⟨c,a,_,b⟩
    exact lower lo hi a b
  · intro le
    obtain ⟨c,e,he,h⟩ : ∃ c e, e ≠ p ∧ Via e c := by
      by_cases h : p = 8
      · exact ⟨_,34,by omega,laterFits⟩
      · exact ⟨_,8,Ne.symm h,earlyFits⟩
    refine ⟨c, restrict hi h.1,h.2.1,?_⟩
    intro i l u
    have small := h.2.2 p lo hi i l u
    simp only [enough,ite_eq_right (Ne.symm he),Nat.add_zero] at small
    exact Nat.lt_of_lt_of_le small le

-- A hypothetical extra edge between 6 and 8 completes a four-clique.
def link (i j : Nat) := Edge 101 i j
def trial (i j : Nat) := link i j || decide (i = 6 ∧ j = 8)
theorem forced {c : Plan} (proper : Proper c 101) (f : Fits c 8 3) : c 6 = c 8 := by
  apply Decidable.byContradiction
  intro neq
  have sound : ∀ i j, trial i j = true → c i ≠ c j := by
    intro i j h
    rcases Bool.or_eq_true_iff.mp h with a|a
    · exact proper i j a
    · obtain ⟨rfl,rfl⟩ := of_decide_eq_true a
      exact neq
  have u := count (xs:=[3,4,6,8]) (k:=3) sound (by decide +kernel) (by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact f i (by omega) (by omega))
  exact (by decide : ¬ [3,4,6,8].length ≤ 3) u

def base12 := [3,4,10,11,14,15,16,18,21,23,27,33]
theorem fresh {c : Plan} (proper : Proper c 101) (f : Fits c 34 12)
    (j : Nat) (hj : j = 35 ∨ j = 44) : ¬ c j < 12 := by
  intro h
  have many : apart link (base12 ++ [j]) = true := by
    rcases hj with rfl|rfl <;> decide +kernel
  have u := count (k:=12) (r:=link) proper many (by
    intro i hi
    rcases List.mem_append.mp hi with old|new
    · have v : base12.all (fun x => decide (1 ≤ x ∧ x ≤ 34)) = true := by decide
      obtain ⟨a,b⟩ := of_decide_eq_true (List.all_eq_true.mp v i old)
      exact f i a b
    · exact List.mem_singleton.mp new ▸ h)
  have size : (base12 ++ [j]).length = 13 := by simp [base12]
  rw [size] at u
  exact (by decide : ¬ 13 ≤ 12) u

def fifteen := [3,4,8,16,23,24,26,28,33,34,35,42,44,47,50]
def forcedLink (i j : Nat) := (link i j || (decide (i = 8) && link 6 j)) ||
  decide (1 ≤ i ∧ i ≤ 34 ∧ (j = 35 ∨ j = 44))

theorem jam {c : Plan} (proper : Proper c 101) (a : Fits c 8 3) (b : Fits c 34 12)
    (d : Fits c 50 14) : False := by
  have sound : ∀ i j, forcedLink i j = true → c i ≠ c j := by
    intro i j h
    rcases Bool.or_eq_true_iff.mp h with left|right
    · rcases Bool.or_eq_true_iff.mp left with hit|alias
      · exact proper i j hit
      · obtain ⟨eq,edge⟩ := Bool.and_eq_true_iff.mp alias
        obtain rfl := of_decide_eq_true eq
        rw [← forced proper a]
        exact proper 6 j edge
    · obtain ⟨lo,hi,hj⟩ := of_decide_eq_true right
      intro same
      exact fresh proper b j hj (same ▸ b i lo hi)
  have test : bench forcedLink fifteen 50 = true := by decide +kernel
  obtain ⟨diff,le⟩ := Bool.and_eq_true_iff.mp test
  have u := count (k:=14) sound diff (by
    intro i hi
    obtain ⟨x,y⟩ := of_decide_eq_true (List.all_eq_true.mp le i hi)
    exact d i x y)
  exact (by decide : ¬ fifteen.length ≤ 14) u

theorem onlyTwo (e : Nat) : Room e ↔ e = 8 ∨ e = 34 := by
  constructor
  · rintro ⟨c,h,_,w⟩
    by_cases a : e = 8
    · exact Or.inl a
    by_cases b : e = 34
    · exact Or.inr b
    have size : ∀ p, 7 ≤ p → p ≤ 101 → e ≠ p → Fits c p (price p) := by
      intro p l u ne
      simpa only [enough, ite_eq_right (Ne.symm ne), Nat.add_zero] using w p l u
    have d : Fits c 50 14 := by
      by_cases r : e = 50
      · have z : Fits c 51 14 := size 51 (by decide) (by decide) (by omega)
        exact fun i l u => z i l (by omega)
      · exact size 50 (by decide) (by decide) r
    exact (jam h (size 8 (by decide) (by decide) a) (size 34 (by decide) (by decide) b) d).elim
  · rintro (rfl|rfl)
    · exact ⟨_,earlyFits⟩
    · exact ⟨_,laterFits⟩

theorem noPerfect : ¬ Room 0 := by rw [onlyTwo]; decide
theorem fullPrice (k : Nat) : (∃ c, Proper c 101 ∧ Keeps c ∧ Fits c 101 k) ↔ 18 ≤ k :=
  single (by decide) (by decide)
theorem noExtraBit : (2^1 < price 8 ∧ price 8 + 1 ≤ 2^2) ∧
    (2^3 < price 34 ∧ price 34 + 1 ≤ 2^4) := by decide
end Kept

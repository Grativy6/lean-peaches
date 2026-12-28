import Keep
import BookData

/- B01–B101 with the same frozen graph as One stamp early. A book is named
   for its exceptional stage (8 or 34). planN is named for the module that
   owns PriceLaw at mark 2, which is a different index. -/
namespace Kept
set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

def six : List Nat := [24,26,28,33,34,45]
def seven := 8 :: six
def Touch (i j : Nat) := link i j = true ∨ link j i = true
def Cross (a b : Plan) (i j : Nat) := Touch i j ∧ a i = b j
def PriceHit (c : Plan) (i : Nat) := i ∈ priced ∧ c i = 2
def Possible (i : Nat) := ∃ c, (Via 8 c ∨ Via 34 c) ∧ PriceHit c i

theorem rejectsPair {c : Plan} {i j : Nat} (ok : Proper c 101) (h : Touch i j) : c i ≠ c j := by
  rcases h with l|r
  · exact ok i j l
  · exact Ne.symm (ok j i r)

theorem keptSix {c : Plan} (h : Keeps c) : c 6 = 2 :=
  congrArg (fun v : List Nat => v.getD 5 0) h

theorem earlyAvoids {a : Plan} (h : Via 8 a) : a 8 ≠ 2 := by
  intro bad
  have h7 : Fits a 7 3 := h.2.2 7 (by decide) (by decide)
  have h8 : Fits a 8 3 := by
    intro i l u
    by_cases q : i = 8
    · rw [q,bad]; decide
    · exact h7 i l (by omega)
  exact jam h.1 h8 (h.2.2 34 (by decide) (by decide)) (h.2.2 50 (by decide) (by decide))

theorem lateUses {b : Plan} (h : Via 34 b) : b 8 = 2 :=
  (forced h.1 (h.2.2 8 (by decide) (by decide))).symm.trans (keptSix h.2.1)

-- PriceLaw through B45, plus B35 and B44, and the already sealed B06.
def test15 : List Nat := [3,4,6,8,16,17,24,26,28,33,34,35,42,44,45]
def missingTwo (i j : Nat) :=
  (link i j || decide (1 ≤ i ∧ i ≤ 34 ∧ (j = 35 ∨ j = 44))) ||
  decide (i = 6 ∧ (j = 8 ∨ j ∈ six))

theorem mustUse {a : Plan} (h : Via 8 a) : ∃ i ∈ six, a i = 2 := by
  by_cases found : 2 ∈ six.map a
  · exact List.mem_map.mp found
  have b : Fits a 34 12 := h.2.2 34 (by decide) (by decide)
  have d : Fits a 45 14 := h.2.2 45 (by decide) (by decide)
  have sound : ∀ i j, missingTwo i j = true → a i ≠ a j := by
    intro i j ok
    rcases Bool.or_eq_true_iff.mp ok with l|r
    · rcases Bool.or_eq_true_iff.mp l with e|x
      · exact h.1 i j e
      · obtain ⟨lo,hi,hj⟩ := of_decide_eq_true x
        intro eq
        exact fresh h.1 b j hj (eq ▸ b i lo hi)
    · obtain ⟨rfl,choice⟩ := of_decide_eq_true r
      rw [keptSix h.2.1]
      intro eq
      rcases choice with rfl|mem
      · exact earlyAvoids h eq.symm
      · exact found (List.mem_map.mpr ⟨j,mem,eq.symm⟩)
  have check15 : bench missingTwo test15 45 = true := by decide +kernel
  obtain ⟨pairs,lim⟩ := Bool.and_eq_true_iff.mp check15
  have n := count (k:=14) sound pairs (by
    intro i mem
    obtain ⟨x,y⟩ := of_decide_eq_true (List.all_eq_true.mp lim i mem)
    exact d i x y)
  exact ((by decide : ¬ test15.length ≤ 14) n).elim

def touchB (i j : Nat) := link i j || link j i
theorem priceEdges {i j : Nat} (x : i ∈ priced) (y : j ∈ priced) (ne : i ≠ j) : Touch i j := by
  have all : priced.all (fun u => priced.all (fun v => decide (u = v) || touchB u v)) = true :=
    by decide +kernel
  have hit := List.all_eq_true.mp (List.all_eq_true.mp all i x) j y
  rcases Bool.or_eq_true_iff.mp hit with e|p
  · exact (ne (of_decide_eq_true e)).elim
  · exact Bool.or_eq_true_iff.mp p

theorem sixInside {i : Nat} (h : i ∈ six) : i ∈ priced ∧ i ≠ 8 := by
  have z : six.all (fun j => decide (j ∈ priced ∧ j ≠ 8)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp z i h)

theorem uniquePrice {a : Plan} {i j : Nat} (h : Proper a 101)
    (x : PriceHit a i) (y : PriceHit a j) : i = j := by
  apply Decidable.byContradiction
  intro ne
  exact rejectsPair h (priceEdges x.1 y.1 ne) (x.2.trans y.2.symm)

theorem inevitable {a b : Plan} (ha : Via 8 a) (hb : Via 34 b) :
    ∃ i ∈ six, PriceHit a i ∧ PriceHit b 8 ∧ Cross a b i 8 := by
  obtain ⟨i,h,eq⟩ := mustUse ha
  obtain ⟨mem,ne⟩ := sixInside h
  exact ⟨i,h,⟨mem,eq⟩,⟨by decide,lateUses hb⟩,
    priceEdges mem (by decide) ne, eq.trans (lateUses hb).symm⟩

def west := stamp plan34
def east := stamp plan8
theorem westWorks : Via 8 west := accepted (by decide +kernel)
theorem eastWorks : Via 34 east := accepted (by decide +kernel)

theorem alternatives (i : Nat) : Possible i ↔ i ∈ seven := by
  constructor
  · rintro ⟨c,h,pc⟩
    rcases h with e|l
    · obtain ⟨j,hj,eq⟩ := mustUse e
      have same := uniquePrice e.1 pc ⟨(sixInside hj).1,eq⟩
      exact List.mem_cons.mpr (Or.inr (same.symm ▸ hj))
    · have same : i = 8 := uniquePrice l.1 pc ⟨by decide,lateUses l⟩
      exact List.mem_cons.mpr (Or.inl same)
  · intro m
    simp only [seven,six,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨east,Or.inr eastWorks,by decide,rfl⟩
    · exact ⟨stamp plan24,Or.inl (accepted (by decide +kernel)),by decide,rfl⟩
    · exact ⟨stamp plan26,Or.inl (accepted (by decide +kernel)),by decide,rfl⟩
    · exact ⟨stamp plan28,Or.inl (accepted (by decide +kernel)),by decide,rfl⟩
    · exact ⟨stamp plan33,Or.inl (accepted (by decide +kernel)),by decide,rfl⟩
    · exact ⟨west,Or.inl westWorks,by decide,rfl⟩
    · exact ⟨stamp plan45,Or.inl (accepted (by decide +kernel)),by decide,rfl⟩

-- The other pressure. A's mark on B34 cannot safely be moved into B.
theorem transfer {a b : Plan} (ha : Via 8 a) (hb : Via 34 b) :
    ∃ j, Cross a b 34 j := by
  apply Classical.byContradiction
  intro safe
  let c : Plan := fun i => if i = 34 then a 34 else b i
  have sep : Proper c 101 := by
    intro i j link ij
    by_cases x : i = 34
    · subst i
      by_cases y : j = 34
      · subst j; exact hb.1 _ _ link rfl
      · exact safe ⟨j,Or.inl link,by simpa [c,y] using ij⟩
    · by_cases y : j = 34
      · subst j; exact safe ⟨i,Or.inr link,by simpa [c,x] using ij.symm⟩
      · exact hb.1 _ _ link (by simpa [c,x,y] using ij)
  have a34 : a 34 < 12 := ha.2.2 34 (by decide) (by decide) 34 (by decide) (by decide)
  have b33 : Fits b 33 12 := hb.2.2 33 (by decide) (by decide)
  refine jam sep ?_ ?_ ?_
  · intro i l u
    simpa [c,show i ≠ 34 by omega] using (show b i < 3 from hb.2.2 8 (by decide) (by decide) i l u)
  · intro i l u
    by_cases x : i = 34
    · simpa [c,x] using a34
    · simpa [c,x] using b33 i l (by omega)
  · intro i l u
    by_cases x : i = 34
    · simp only [c,x,ite_true]; omega
    · simpa [c,x] using (show b i < 14 from hb.2.2 50 (by decide) (by decide) i l u)

def tight (a b : Plan) := (ids 101).all fun j =>
  (prior.getD j []).all fun i =>
    decide (a i ≠ b j) && (decide (a j ≠ b i) || decide (j = 34 ∧ i = 8))

theorem pairOnly (i j : Nat) : Cross west east i j ↔ i = 34 ∧ j = 8 := by
  have h : tight west east = true := by decide +kernel
  have tested : ∀ i j, link i j = true → west i ≠ east j ∧
      (west j ≠ east i ∨ (j = 34 ∧ i = 8)) := by
    intro x y e
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
    have ok := List.all_eq_true.mp (List.all_eq_true.mp h y
      (in_ids.mpr (of_decide_eq_true u))) x (List.contains_iff_mem.mp v)
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨of_decide_eq_true l,(Bool.or_eq_true_iff.mp r).imp of_decide_eq_true of_decide_eq_true⟩
  constructor
  · rintro ⟨h',same⟩
    rcases h' with up|down
    · exact ((tested i j up).1 same).elim
    · exact (tested j i down).2.resolve_left (fun ne => ne same)
  · rintro ⟨rfl,rfl⟩
    exact ⟨Or.inr (by decide +kernel),rfl⟩

-- A vocabulary maps short name identifiers to module lists. Code 0 is PriceLaw.
-- Duplicate ownership rows alone would lose the name, so keep the identifier.
abbrev Dictionary := Nat → List Nat
def Agrees (d : Dictionary) :=
  d 0 = priced ∧
  (∀ k, 34 ∈ d k → 8 ∈ d k → k = 0) ∧
  (∀ i j, Touch i j ↔ i ≠ j ∧ ∃ k, i ∈ d k ∧ j ∈ d k)
def Dispute (d : Dictionary) (a b : Plan) (k t : Nat) :=
  ∃ i j, i ∈ d k ∧ j ∈ d k ∧ i ≠ j ∧ a i = t ∧ b j = t

theorem fixedSlip {d : Dictionary} (hd : Agrees d) {a b : Plan} (ha : Via 8 a)
    (hb : Via 34 b) : Dispute d a b 0 2 := by
  obtain ⟨i,m,x,y,_⟩ := inevitable ha hb
  refine ⟨i,8,?_,?_,(sixInside m).2,x.2,y.2⟩
  · rw [hd.1]; exact x.1
  · rw [hd.1]; exact y.1

theorem singletonForcesOwners {d : Dictionary} (hd : Agrees d) {a b : Plan}
    (ha : Via 8 a) (hb : Via 34 b)
    (one : ∀ k t, Dispute d a b k t → k = 0 ∧ t = 2) : PriceHit a 34 ∧ PriceHit b 8 := by
  obtain ⟨j,edge,eq⟩ := transfer ha hb
  obtain ⟨ne,k,x,y⟩ := (hd.2.2 _ _).mp edge
  obtain ⟨_,hit⟩ := one k (a 34) ⟨34,j,x,y,ne,rfl,eq.symm⟩
  exact ⟨⟨by decide,hit⟩,by decide,lateUses hb⟩

theorem minimum {d : Dictionary} (hd : Agrees d) (u v : Nat) :
    (∃ a b, Via 8 a ∧ Via 34 b ∧ ∀ k t, Dispute d a b k t ↔ k = u ∧ t = v) ↔
    u = 0 ∧ v = 2 := by
  constructor
  · rintro ⟨a,b,x,y,one⟩
    obtain ⟨h1,h2⟩ := (one _ _).mp (fixedSlip hd x y)
    exact ⟨h1.symm,h2.symm⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨west,east,westWorks,eastWorks,?_⟩
    intro k t
    constructor
    · rintro ⟨i,j,x,y,ne,s,r⟩
      obtain ⟨rfl,rfl⟩ := (pairOnly i j).mp ⟨(hd.2.2 i j).mpr ⟨ne,k,x,y⟩,s.trans r.symm⟩
      exact ⟨hd.2.1 k x y,s.symm⟩
    · rintro ⟨rfl,rfl⟩
      exact fixedSlip hd westWorks eastWorks

end Kept

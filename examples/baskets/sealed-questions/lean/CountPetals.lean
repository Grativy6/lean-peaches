import EveryVoice
import PrivatePart
import Inspect

namespace CountPetals
open Layouts ThreeMarks PrivateLabels Sunflower EveryVoice FieldTest FiftyTwo Candidates Inspect
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192



-- Equality of the sets of observer records, independent of their order.
def SameTeam (xs ys : List Nat) := ∀ x, x∈xs ↔ x∈ys
def Minimum (n : Nat) (xs : List Nat) :=
  Valid xs ∧ Essential xs ∧ xs.length=n ∧ weight (pool xs)=n+4

-- One representative of every minimum team, with no two representing the same team.
def Census (n total : Nat) (cs : List Candidates.Code) :=
  cs.Nodup ∧ cs.length=total ∧
  (∀ t, t∈cs → Minimum n (rows t)) ∧
  (∀ xs, Minimum n xs → ∃ t, t∈cs ∧ SameTeam xs (rows t)) ∧
  (∀ t s, t∈cs → s∈cs → SameTeam (rows t) (rows s) → t=s)

theorem weights_law (n x : Nat) : x∈ofWeight n ↔ x<2048 ∧ weight x=n := by
  simp only [ofWeight,List.mem_filter,grid_law,beq_iff_eq]

theorem row_law (t : Candidates.Code) (x : Nat) :
    x∈rows t ↔ x∈designs ∧ Layouts.subset t.2 x=true ∧ Layouts.subset x t.1=true := by
  simp only [rows,List.mem_filter,Bool.and_eq_true]

theorem sound_law (n : Nat) (t : Candidates.Code) (h : inspect n t=true) :
    Minimum n (rows t) ∧ pool (rows t)=t.1 ∧ weight t.2=4 := by
  simp only [inspect,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨len,p⟩,sz⟩,cw⟩,won⟩,lost⟩ := h
  have v : Valid (rows t) :=
    ⟨List.Pairwise.filter _ Layouts.distinct_law,fun x i => ((CountPetals.row_law t x).mp i).1⟩
  have e : Essential (rows t) := by
    constructor
    · rw [p]
      exact above_law _ won
    intro ys d
    exact veto_law _ (below_law _ (List.all_eq_true.mp lost ys d))
  exact ⟨⟨v,e,len,by rw [p];exact sz⟩,p,cw⟩

theorem eligible_law (n : Nat) (xs : List Nat) (c : Nat) (two : 2≤n)
    (h : Minimum n xs) (wc : weight c=4) (core : ∀ x,x∈xs → Layouts.subset c x=true) :
    (pool xs,c)∈scan n := by
  obtain ⟨v,e,len,sz⟩ := h
  have small := pooled_law xs v
  obtain ⟨x,hx⟩ : ∃ x, x∈xs := by
    cases xs with
    | nil => simp at len;omega
    | cons x xs => exact ⟨x,by simp⟩
  have cw := trans_law (core x hx) (PrivateLabels.row_law x xs hx)
  have u : pool xs∈ofWeight (n+4) := (weights_law _ _).mpr ⟨small,sz⟩
  have ok := (entire_law _ small).1.mp e.1
  apply List.mem_flatMap.mpr
  refine ⟨pool xs,List.mem_filter.mpr ⟨u,ok⟩,List.mem_map.mpr ⟨c,?_,rfl⟩⟩
  apply List.mem_filter.mpr
  refine ⟨(weights_law _ _).mpr ⟨Nat.lt_of_le_of_lt (shrink_law _ _ cw) small,wc⟩,?_⟩
  unfold admits
  apply Bool.and_eq_true_iff.mpr
  refine ⟨cw,List.all_eq_true.mpr ?_⟩
  intro w hw
  obtain ⟨win,inside⟩ := List.mem_filter.mp hw
  apply beq_iff_eq.mpr
  exact PrivatePart.cover_law xs c w small (by omega) (by omega) wc core cw inside
    (((essential_law _ v).mp e).2 w win inside)

theorem complete_law (n : Nat) (cs : List Candidates.Code) (two : 2≤n)
    (agrees : scan n=cs) (pass : cs.all (inspect n)=true)
    (xs : List Nat) (h : Minimum n xs) : ∃ t, t∈cs ∧ SameTeam xs (rows t) := by
  obtain ⟨v,e,len,sz⟩ := h
  obtain ⟨c,wc,core,_⟩ := (EveryVoice.equality_law xs v e (by omega)).mp (by omega)
  let t : Candidates.Code := (pool xs,c)
  have ht : t∈cs := agrees ▸ eligible_law n xs c two ⟨v,e,len,sz⟩ wc core
  have r := (sound_law _ t (List.all_eq_true.mp pass _ ht)).1
  have f (x : Nat) (i : x∈xs) : x∈rows t :=
    (CountPetals.row_law t _).mpr ⟨v.2 _ i,core _ i,PrivateLabels.row_law _ _ i⟩
  refine ⟨t,ht,?_⟩
  intro x
  refine ⟨f x,?_⟩
  intro ix
  by_contra missing
  have g : x::xs ⊆ rows t := by
    intro y iy
    rcases List.mem_cons.mp iy with rfl|j
    · exact ix
    exact f y j
  have k := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨missing,v.1⟩) g
  rw [List.length_cons,len,r.2.2.1] at k
  omega

theorem identify_law (n : Nat) (t : Candidates.Code) (cert : inspect n t=true)
    (x y : Nat) (i : x∈rows t) (j : y∈rows t) (d : x≠y) : x &&& y=t.2 := by
  obtain ⟨_,_,wc⟩ := sound_law _ _ cert
  obtain ⟨hx,cx,_⟩ := (CountPetals.row_law _ _).mp i
  obtain ⟨hy,cy,_⟩ := (CountPetals.row_law _ _).mp j
  obtain ⟨lo,wx⟩ := (sample_law _).mp hx
  obtain ⟨hi,wy⟩ := (sample_law _).mp hy
  exact Sunflower.same_law x y t.2 4 lo hi d cx cy wx wy wc

theorem unique_law (n : Nat) (two : 2≤n) (t s : Candidates.Code)
    (pt : inspect n t=true) (ps : inspect n s=true)
    (eq : SameTeam (rows t) (rows s)) : t=s := by
  obtain ⟨⟨v,_,len,_⟩,poolT,_⟩ := sound_law _ _ pt
  have poolS := (sound_law _ _ ps).2.1
  have h1 := monotone_law _ _ (fun x => (eq x).mp)
  have h2 := monotone_law _ _ (fun x => (eq x).mpr)
  apply Prod.ext
  · rw [←poolT,←poolS]
    exact Nat.le_antisymm (shrink_law _ _ h1) (shrink_law _ _ h2)
  obtain ⟨x,y,i,j,d⟩ : ∃ x y, x∈rows t ∧ y∈rows t ∧ x≠y := by
    have nd := v.1
    generalize rows t = l at len nd ⊢
    rcases l with _|⟨x,_|⟨y,r⟩⟩
    · simp at len;omega
    · simp at len;omega
    refine ⟨x,y,by simp,by simp,?_⟩
    intro e
    exact (List.nodup_cons.mp nd).1 (by simp [e])
  exact (identify_law _ _ pt x y i j d).symm.trans
    (identify_law _ _ ps x y ((eq x).mp i) ((eq y).mp j) d)

theorem roster_law (n total : Nat) (cs : List Candidates.Code) (two : 2≤n)
    (agrees : scan n=cs) (pass : cs.all (inspect n)=true) (nd : cs.Nodup) (len : cs.length=total) :
    Census n total cs := by
  refine ⟨nd,len,fun t ht => (sound_law _ _ (List.all_eq_true.mp pass _ ht)).1,
    complete_law n cs two agrees pass,?_⟩
  intro t s i j h
  exact CountPetals.unique_law n two t s (List.all_eq_true.mp pass _ i) (List.all_eq_true.mp pass _ j) h

theorem quartets_law : Census 4 96 quartets :=
  roster_law 4 96 quartets (by decide) census4_law pass4_law Inspect.totals_law.1 Inspect.totals_law.2.2.1

theorem quintets_law : Census 5 2 quintets :=
  roster_law 5 2 quintets (by decide) census5_law pass5_law Inspect.totals_law.2.1 Inspect.totals_law.2.2.2.1


theorem exact_law :
    Census 4 96 quartets ∧ Census 5 2 quintets ∧
    quintets.map rows=[[107,110,122,234,362],[107,110,122,362,618]] :=
  ⟨quartets_law,quintets_law,both_law.1⟩
end CountPetals

import ImageForm
import FourSigns
import ConicClock
import WallTimes
import TimeBoxes
import ClockFaces
import ThreeKnots
import FourY
import ThreeX
import Secants
import Parabola
import FewValues
import PickEvents
import BowForm
import Cap
import BandTable
import SwapY
import FourRivals
import TileChoice
import AllFour
import FineWindows
import OneAway
import Survival
import ExactCell
import FarSide
import Landmarks
import Layouts
import FieldTest
import Winners
import EllipseTest
import Escapes
import EscapesII
import EscapesIII
import EscapesIV
import FiftyTwo
import HardCases
noncomputable section
namespace ThirtyOne
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest Winners EllipseTest Escapes EscapesII EscapesIII EscapesIV FiftyTwo HardCases
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




def Explains (m : Nat) (r : HardCases.Path) := Rival m r.1 r.2.1 r.2.2

def Serves (test : Nat → HardCases.Path → Prop) (pool : List HardCases.Path) :=
  ∀ m, m∈designs → ¬Wins m → ∃ r, r∈pool ∧ test m r

theorem link_law (m : Nat) (r : HardCases.Path) (e : Explains m r) : Spoils m r :=
  ⟨e.1,fun h => lt_asymm h.2 e.2.1.2,Or.inr ⟨15,e.2.2.1,e.2.2.2⟩⟩

theorem assemble_law (l : List Nat) (each : ∀ m, m∈l → Defeat m) :
    ∃ pool : List HardCases.Path, pool.length=l.length ∧
      ∀ m, m∈l → ∃ r, r∈pool ∧ Explains m r := by
  induction l with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨p,q,d,h⟩ := each a (by simp)
    obtain ⟨rs,sz,cov⟩ := ih (fun m hm => each m (List.mem_cons_of_mem _ hm))
    refine ⟨(p,q,d)::rs,by simp [sz],?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl|t
    · exact ⟨(p,q,d),by simp,h⟩
    obtain ⟨r,mem,b⟩ := cov _ t
    exact ⟨r,List.mem_cons_of_mem _ mem,b⟩

theorem supply_law : ∃ pool : List HardCases.Path, pool.length=31 ∧ Serves Explains pool := by
  obtain ⟨pool,g,f⟩ := assemble_law maximal negatives_law
  refine ⟨pool,g.trans table_law.2.2.2.1,?_⟩
  intro m h no
  have left := ((entire_law m ((sample_law _).mp h).1).2.1).mp no
  obtain ⟨s,i,j⟩ := List.any_eq_true.mp left
  obtain ⟨r,member,e⟩ := f _ i
  exact ⟨r,member,less_law j e⟩

theorem charge_law (ms : List Nat) (u : ms.Nodup) (incl : ∀ m, m∈ms → m∈privateRows)
    (pool : List HardCases.Path) (cov : ∀ m, m∈ms → ∃ r, r∈pool ∧ Spoils m r) :
    ms.length ≤ pool.length := by
  induction ms generalizing pool with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨r,mem,bad⟩ := cov x (by simp)
    obtain ⟨l,k,eq⟩ := List.mem_iff_append.mp mem
    subst pool
    have step (m : Nat) (hm : m∈xs) : ∃ t, t∈l++k ∧ Spoils m t := by
      have inc := List.mem_cons_of_mem x hm
      obtain ⟨t,v,h⟩ := cov _ inc
      refine ⟨t,?_,h⟩
      rcases List.mem_append.mp v with a|b
      · exact List.mem_append.mpr (Or.inl a)
      rcases List.mem_cons.mp b with e|g
      · subst t
        have z := HardCases.distinct_law x m (incl _ (by simp)) (incl _ inc) r bad h
        exact ((List.nodup_cons.mp u).1 (z.symm ▸ hm)).elim
      exact List.mem_append.mpr (Or.inr g)
    have n := ih (List.nodup_cons.mp u).2 (fun m h => incl _ (List.mem_cons_of_mem x h)) (l++k) step
    simp only [List.length_cons,List.length_append] at *
    omega

theorem minimum_law :
    (∃ pool : List HardCases.Path, pool.length=31 ∧ Serves Explains pool ∧ Serves Spoils pool) ∧
    ∀ pool, Serves Spoils pool → 31 ≤ pool.length := by
  constructor
  · obtain ⟨s,n,h⟩ := supply_law
    refine ⟨s,n,h,?_⟩
    intro m i k
    obtain ⟨r,t,e⟩ := h m i k
    exact ⟨r,t,link_law _ _ e⟩
  intro pool service
  have len := table_law.2.2.2.2.2.1
  have nodup := table_law.2.2.2.2.2.2
  rw [←len]
  apply charge_law privateRows nodup (fun _ h => h) pool
  intro m hm
  exact service m (hard_law m hm).1 (hard_law m hm).2.1
end ThirtyOne

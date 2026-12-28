import WireFrame
import FourRows
import Layouts
namespace FindPins
open WireFrame FourRows
set_option maxHeartbeats 50000000
set_option maxRecDepth 15000

def four : Seq := [1547,659,1315,789]
def five : Seq := [1547,659,1171,1293,1109]
def eleven : Seq := [1561,661,1557,1603,1574,1558,1109,1571,1606,707,1573]
def signatures (r : Seq) := (List.range 11).map (fun i => r.foldr (fun m v => bit m i + 2*v) 0)
def counts (r : Seq) := (List.range 11).map (seen r)
def roster (r : Seq) := r.Nodup ∧ ∀ m∈r, m∈Layouts.winners
def Indexed (r : Seq) := roster r ∧ Fits r.length (signatures r)
def Scrambled (r : Seq) := Indexed r ∧ Rigid r.length (signatures r)
def Counted (r : Seq) := roster r ∧ Tallies r.length (counts r)

theorem fit_check {k : Nat} {s : Seq} (e : s.length=11 ∧ s.Nodup ∧
   s.all (fun m => decide (m<2^k))=true ∧ (List.range k).all (fun j => seen s j == 5)=true) : Fits k s :=
  ⟨e.1,e.2.1,fun m h => of_decide_eq_true (List.all_eq_true.mp e.2.2.1 m h),
    fun j h => eq_of_beq (List.all_eq_true.mp e.2.2.2 j (List.mem_range.mpr h))⟩

theorem tally_check {k : Nat} {s : Seq} (e : s.length=11 ∧ s.Nodup ∧
   s.all (fun m => decide (m<k+1))=true ∧ s.sum=5*k) : Tallies k s :=
  ⟨e.1,e.2.1,fun m h => of_decide_eq_true (List.all_eq_true.mp e.2.2.1 m h),e.2.2.2⟩

theorem roster_check {r : Seq} (e : r.Nodup ∧ r.all (fun m => decide (m∈Layouts.winners))=true) :
    roster r := ⟨e.1,fun m h => of_decide_eq_true (List.all_eq_true.mp e.2 m h)⟩

theorem rigid_check {k : Nat} {s : Seq}
    (e : (orders k (List.range k)).all (fun p => !(collision s p))=true) : Rigid k s := by
  intro p legal maps m hm
  have order := enumerates_orders legal
  rw [legal.length_eq,List.length_range] at order
  have good := List.all_eq_true.mp e p order
  apply Classical.byContradiction
  intro bad
  have bitBad : (rowcode p m != m)=true := by simp [bad]
  have hit : collision s p = true := Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true maps,List.any_eq_true.mpr ⟨m,hm,bitBad⟩⟩
  simp [hit] at good

theorem named_law : Indexed four :=
  ⟨roster_check (by decide +kernel),fit_check (by decide +kernel)⟩

theorem shuffle_law : Scrambled five :=
  ⟨⟨roster_check (by decide +kernel),fit_check (by decide +kernel)⟩,rigid_check (by decide +kernel)⟩

theorem tally_law : Counted eleven :=
  ⟨roster_check (by decide +kernel),tally_check (by decide +kernel)⟩

theorem full_law : counts Layouts.winners=[39,26,31,12,17,11,19,23,13,27,42] ∧
    Counted Layouts.winners :=
  ⟨by decide +kernel,roster_check (by decide +kernel),tally_check (by decide +kernel)⟩

theorem prices_law (b : Nat) :
   ((∃ r, Indexed r ∧ r.length≤b) ↔ 4≤b) ∧
   ((∃ r, Scrambled r ∧ r.length≤b) ↔ 5≤b) ∧
   ((∃ r, Counted r ∧ r.length≤b) ↔ 11≤b) := by
  exact ⟨⟨fun ⟨_,h,l⟩ => Nat.le_trans (named_lower h.2) l,fun u => ⟨four,named_law,u⟩⟩,
    ⟨fun ⟨_,h,l⟩ => Nat.le_trans (erased_lower h.1.2 h.2) l,fun u => ⟨five,shuffle_law,u⟩⟩,
    ⟨fun ⟨_,h,l⟩ => Nat.le_trans (counts_lower h.2) l,fun u => ⟨eleven,tally_law,u⟩⟩⟩
end FindPins

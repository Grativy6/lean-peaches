import FindPins
open WireFrame FourRows FindPins
namespace NoSilent
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
def bright : Seq := [1547,405,1318,710]
def clearFive : Seq := [1547,659,1299,1109,677]
def fourteen : Seq := [1561,1317,661,1557,405,1603,1574,1558,1571,659,1293,677,1555,1669]

theorem least_sum (s : Seq) (n : s.Nodup) (len : s.length=11)
    (upper : ∀ m∈s, m<14) (live : 0∉s) : 66≤s.sum := by
  obtain ⟨p,h⟩ := sorted_law n upper
  have m := enumerates h
  rw [←p.length_eq,len] at m
  have small : (picks 11 (List.range 14)).all (fun t => t.contains 0 || decide (66≤t.sum))=true := by
    decide +kernel
  have v := List.all_eq_true.mp small _ m
  have none : 0∉trim 14 s := fun q => live (p.symm.subset q)
  rw [sum_perm p]
  simpa [none] using v

theorem minimum_law {k : Nat} {s : Seq} (h : Tallies k s) (live : 0∉s) : 14≤k := by
  apply Nat.le_of_not_lt
  intro small
  have g := least_sum s h.2.1 h.1 (fun m p => Nat.lt_of_lt_of_le (h.2.2.1 m p) small) live
  have e := h.2.2.2
  omega

theorem bright_law : Indexed bright ∧ 0∉signatures bright :=
  ⟨⟨roster_check (by decide +kernel),fit_check (by decide +kernel)⟩,by decide +kernel⟩
theorem clear_law : Scrambled clearFive ∧ 0∉signatures clearFive :=
  ⟨⟨⟨roster_check (by decide +kernel),fit_check (by decide +kernel)⟩,
      rigid_check (by decide +kernel)⟩,by decide +kernel⟩
theorem fourteen_law : Counted fourteen ∧ 0∉counts fourteen :=
  ⟨⟨roster_check (by decide +kernel),tally_check (by decide +kernel)⟩,by decide +kernel⟩

theorem prices_law (b : Nat) :
   ((∃ r, (Indexed r ∧ 0∉signatures r) ∧ r.length≤b) ↔ 4≤b) ∧
   ((∃ r, (Scrambled r ∧ 0∉signatures r) ∧ r.length≤b) ↔ 5≤b) ∧
   ((∃ r, (Counted r ∧ 0∉counts r) ∧ r.length≤b) ↔ 14≤b) := by
  exact ⟨⟨fun ⟨_,⟨h,_⟩,l⟩ => Nat.le_trans (named_lower h.2) l,fun u => ⟨bright,bright_law,u⟩⟩,
    ⟨fun ⟨_,⟨h,_⟩,l⟩ => Nat.le_trans (erased_lower h.1.2 h.2) l,fun u => ⟨clearFive,clear_law,u⟩⟩,
    ⟨fun ⟨_,⟨h,m⟩,l⟩ => Nat.le_trans (minimum_law h.2 m) l,fun u => ⟨fourteen,fourteen_law,u⟩⟩⟩
end NoSilent

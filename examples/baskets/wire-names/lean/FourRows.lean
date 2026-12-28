import WireFrame
namespace FourRows
open WireFrame
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

def exchanges : List Seq := [[1,0,2,3],[2,1,0,3],[3,1,2,0],[0,2,1,3],[0,3,2,1],[0,1,3,2],[1,0,3,2],[2,3,0,1],[3,2,1,0]]
def balanced (s : Seq) := (List.range 4).all fun j => seen s j == 5
def masks : List Seq := (picks 11 (List.range 16)).filter balanced
def collision (s p : Seq) := decide ((s.map (rowcode p)).Perm s) && s.any (fun m => rowcode p m != m)

theorem symmetry_law :
    masks.length=64 ∧ masks.all (fun s => exchanges.any (collision s))=true := by decide +kernel

theorem erased_lower {k : Nat} {s : Seq} (f : Fits k s) (h : Rigid k s) : 5 ≤ k := by
  apply Nat.le_of_not_lt
  intro u
  have z := named_lower f
  have ek : k=4 := by omega
  subst k
  obtain ⟨l,d,b,v⟩ := f
  let t := trim 16 s
  have ht : s.Perm t ∧ t.Sublist (List.range 16) := sorted_law d b
  have eq : t.length=11 := ht.1.length_eq.symm.trans l
  have mem : t∈masks := by
    apply List.mem_filter.mpr
    constructor
    · simpa only [eq] using enumerates ht.2
    · apply List.all_eq_true.mpr
      intro j a
      have e : seen s j = seen t j := (ht.1.filter _).length_eq
      rw [←e,v j (List.mem_range.mp a)]
      exact beq_self_eq_true _
  have g := List.all_eq_true.mp symmetry_law.2 t mem
  obtain ⟨p,r,o⟩ := List.any_eq_true.mp g
  have legal : exchanges.all (fun a => decide (a.Perm (List.range 4))) = true := by decide +kernel
  have perm := of_decide_eq_true (List.all_eq_true.mp legal p r)
  obtain ⟨e,i⟩ := Bool.and_eq_true_iff.mp o
  have pm : (t.map (rowcode p)).Perm t := of_decide_eq_true e
  have same := h p perm (((ht.1.map _).trans pm).trans ht.1.symm)
  obtain ⟨m,g,fail⟩ := List.any_eq_true.mp i
  rw [same m (ht.1.symm.subset g)] at fail
  simp at fail
end FourRows

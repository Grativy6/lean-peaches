import Retries

/-! A different caller population. Count possible extra source states,
with one request on each actual visit. No extra access is assumed. -/
namespace PrimeWorkshop.ReturnPath
open Triangle

/-- In a larger roster the sender still knows the aligned answer. -/
def Cover {Q : Type} (more : ℕ → Prop) (ask : Reading → Q → Prop) :=
  ∀ a ∈ calls, ∀ q, ask (raw a) q → ∃ b, (b ∈ calls ∨ more b) ∧
    b ≠ a ∧ answer b = answer a ∧ ask (raw b) q

/-- One new possible source cannot cover both the arrival and the
question. This applies to any supported requests on the old readings. -/
theorem lower {Q : Type} {ask : Reading → Q → Prop} {reply : Q → Answer → Bool}
    (ok : Correct ask reply) (live : ∀ d ∈ calls, ∃ q, ask (raw d) q)
    {more : ℕ → Prop} (cover : Cover more ask) :
    ∃ a b, more a ∧ more b ∧ a ∉ calls ∧ b ∉ calls ∧ a ≠ b := by
  have extra (d : ℕ) (c : d ∈ calls) (q : Q) (used : ask (raw d) q)
      (unique : ¬Other ask d q) : ∃ b, more b ∧ b ∉ calls ∧ answer b = answer d := by
    obtain ⟨b,cb,ne,e,h⟩ := cover d c q used
    have outside : b ∉ calls := fun i => unique ⟨b,i,ne,e,h⟩
    exact ⟨b,cb.resolve_left outside,outside,e⟩
  obtain ⟨q,h⟩ := live 39 (by decide)
  have alone : ¬ Other ask 39 q := by
    rintro ⟨b,cb,ne,e,_⟩
    have eq : b ∈ calls.filter (fun t => answer t == answer 39) :=
      List.mem_filter.mpr ⟨cb,by simpa using e⟩
    simp [arrival,ne] at eq
  obtain ⟨a,ca,na,ea⟩ := extra 39 (by decide) q h alone
  obtain ⟨t,u⟩ := live 29 (by decide)
  rcases unavoidable ok t u with first|second
  · obtain ⟨b,cb,nb,eb⟩ := extra 29 (by decide) t u first
    refine ⟨a,b,ca,cb,na,nb,?_⟩
    exact fun same => (by decide : answer 39 ≠ answer 29)
      (ea.symm.trans ((congrArg answer same).trans eb))
  · obtain ⟨b,cb,nb,eb⟩ := extra 48 (by decide) t u second
    refine ⟨a,b,ca,cb,na,nb,?_⟩
    exact fun same => (by decide : answer 39 ≠ answer 48)
      (ea.symm.trans ((congrArg answer same).trans eb))

def revised : List ℕ := [2,9,10,29,30,39,48,50,58,61,67,72,83,86,94,96,101,108]

theorem extra_only (d : ℕ) : d ∈ revised ↔ d = 2 ∨ d = 30 ∨ d ∈ calls := by
  simp only [revised,calls,List.mem_cons,List.not_mem_nil,or_false]
  tauto

/-- A decision based entirely on the retained raw reading. -/
def gate (r : Reading) : Bool := revised.any fun a => raw a == r

theorem exact_roster :
    (List.range 115).filter (fun d => allowed d && gate (raw d)) =
      revised := by decide +kernel

def fixed (d : ℕ) := question (raw d) false

set_option maxHeartbeats 4000000 in
theorem decodes : Works 114 (fun d => respond (fixed d) (answer d)) :=
  checked (by decide +kernel)

/-- A single alternative survives every number of identical queries. -/
theorem partner (d : ℕ) (hd : d ∈ revised) :
    ∃ e ∈ revised, e ≠ d ∧ answer e = answer d ∧ fixed e = fixed d := by
  have tested : ∀ a ∈ revised, ∃ b ∈ revised,
      b ≠ a ∧ answer b = answer a ∧ fixed b = fixed a := by decide +kernel
  exact tested d hd

theorem exactly_two :
    ∀ a ∈ revised, (revised.filter fun b =>
      answer b == answer a && fixed b == fixed a).length = 2 := by decide +kernel

#print axioms lower
#print axioms extra_only
#print axioms exactly_two
#print axioms exact_roster
#print axioms decodes
#print axioms partner
end PrimeWorkshop.ReturnPath

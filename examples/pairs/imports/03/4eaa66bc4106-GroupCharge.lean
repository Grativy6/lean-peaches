import NoCheaperList

/- Address naming is free as in the original problem.
   The allocator can see the list but only d low bits of the
   current position. Each indistinguishable group pays its maximum. -/
noncomputable section
namespace Budget137
open Window.Addresses Finset
set_option maxRecDepth 16000
abbrev Valid (s : Finset ℕ) := Meter 137 127 134 s
def Grouped (s : Finset ℕ) (d : ℕ) (t : ℕ → ℕ) :=
  ∀ i∈s, ∀ j∈s, i ≡ j [MOD 2^d] → t i=t j
def Asks (s : Finset ℕ) (d m B : ℕ) :=
  ∃ t, Grouped s d t ∧ (∑ i ∈ s,t i)≤m ∧ Supported 137 s t B
def plan (s : Finset ℕ) (d i : ℕ) :=
  s.sup fun j => if i%2^d=j%2^d then request s 134 j else 0
def charge (s : Finset ℕ) (d : ℕ) := ∑ i ∈ s, plan s d i

variable {s t : Finset ℕ} {d i j m B : ℕ} {f : ℕ → ℕ}

theorem as_needed (mem : j∈s) (eq : i ≡ j [MOD 2^d]) :
    request s 134 j ≤ plan s d i := by
  unfold plan
  have u := le_sup (s:=s) (f:=fun k => if i%2^d=k%2^d then request s 134 k else 0) mem
  rwa [ite_eq_left (show i%2^d=j%2^d from eq)] at u

theorem bound (v : ∀ j∈s, i ≡ j [MOD 2^d] → request s 134 j≤m) :
    plan s d i≤m := by
  apply Finset.sup_le
  intro j hj
  split
  · exact v j hj (by assumption)
  · exact Nat.zero_le _

theorem valid_choice (s : Finset ℕ) (d : ℕ) : Grouped s d (plan s d) := by
  intro i _ j _ eq
  unfold plan
  simp_rw [show i%2^d=j%2^d from eq]

theorem optimum (H : Valid s) (late : 13≤B) : Asks s d m B ↔ charge s d≤m := by
  have test : stopAt s 134≤B := (other_plan H).2.2.1.trans_le late
  constructor
  · rintro ⟨choices,grouped,size,ok⟩
    have need := (counts_price H test).mp ok
    apply le_trans _ size
    apply sum_le_sum
    intro i hi
    exact bound fun j hj eq => (need j hj).trans_eq (grouped i hi j hj eq).symm
  · intro size
    exact ⟨plan s d,valid_choice s d,size,(counts_price H test).mpr
      fun _ hi => as_needed hi (Nat.ModEq.refl _)⟩

theorem same_cut (h : Same s t f) (a : i∈s) (b : j∈s) :
    i ≡ j [MOD 2^d] ↔ f i ≡ f j [MOD 2^d] := by
  by_cases eq : i=j
  · subst j;constructor <;> intro _ <;> exact Nat.ModEq.refl _
  have ne := fun e => eq (h.one a b e)
  rw [pair_iff eq,pair_iff ne,h.bits _ a _ b eq]

theorem same_fee (h : Same s t f) (a : i∈s) :
    request s 134 i=request t 134 (f i) := by
  rw [request,request,h.rent_eq a,h.radius_eq a]

theorem shared_cost (h : Same s t f) (d : ℕ) : charge s d=charge t d := by
  apply sum_bij (fun i _ => f i) (fun i hi => h.maps hi) (fun _ a _ b => h.one a b)
  · intro j hj;obtain ⟨i,hi,rfl⟩ := h.onto hj;exact ⟨_,hi,rfl⟩
  intro i hi
  apply le_antisymm
  · apply bound
    intro j hj eq
    rw [same_fee h hj]
    exact as_needed (h.maps hj) ((same_cut h hi hj).mp eq)
  · apply bound
    intro j hj eq
    obtain ⟨v,hv,rfl⟩ := h.onto hj
    rw [←same_fee h hv]
    exact as_needed hv ((same_cut h hi hv).mpr eq)

theorem invariant (H : Valid s) (d : ℕ) : charge s d=charge short137 d := by
  obtain ⟨g,same⟩ := record_shape H.normal short_complete.normal short_complete.present
  exact shared_cost same d

def total : ℕ → ℕ
  | 0 => 1781
  | 1 => 1574
  | 2 => 1438
  | 3 => 1149
  | 4 => 707
  | 5 => 483
  | 6 => 389
  | _ => 351

set_option maxHeartbeats 6000000 in
theorem costs : ∀ d : Fin 8, charge short137 d.val=total d.val := by decide +kernel

theorem price (H : Valid s) (d : ℕ) : charge s d=total d := by
  rw [invariant H d]
  by_cases h : d<8
  · exact costs ⟨d,h⟩
  have last : total d=351 := by
    unfold total
    split <;> omega
  rw [last]
  have seven : charge short137 7 = 351 := costs 7
  apply le_antisymm
  · rw [←seven]
    apply sum_le_sum
    intro i hi
    apply bound
    intro j hj eq
    exact as_needed hj (eq.of_dvd (Nat.pow_dvd_pow _ (by omega)))
  have sum : (∑ i∈short137, request short137 134 i)=351 := (exact_plan _ le_rfl).2.1
  rw [←sum]
  exact sum_le_sum (fun _ h => as_needed h (Nat.ModEq.refl _))

theorem curve (H : Valid s) (late : 13≤B) : Asks s d m B ↔ total d≤m := by
  rw [optimum H late,price H]

theorem all_lists (d m B : ℕ) (late : 13≤B) :
    (∃ s : Finset ℕ, Valid s ∧ Asks s d m B) ↔ total d≤m := by
  constructor
  · rintro ⟨s,h,v⟩
    exact (curve h late).mp v
  · exact fun e => ⟨short137,short_complete,(curve short_complete late).mpr e⟩

end Budget137

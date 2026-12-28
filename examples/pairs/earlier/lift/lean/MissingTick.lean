import Windows
namespace Lift

def hit (N i j t : Nat) := decide (i+t%N<N) && decide (N≤j+t%N)
def lostMenu (ts : List Nat) (e : Nat) : Schedules :=
  fun xs => xs.Sublist ts ∧ ts.length≤xs.length+e
def robust (N K e : Nat) (ts : List Nat) :=
  ∀ i, i+K<N → e<(ts.filter (hit N i (i+K))).length

variable {N K i j k t e : Nat} {ts xs : List Nat} {menu : Schedules}

theorem hit_iff : hit N i j t=true ↔ splits N i j t := by simp [hit,splits]
theorem lengths (p : Nat → Bool) (ts : List Nat) :
    (ts.filter p).length+(ts.filter fun t => !(p t)).length=ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h:p t <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega

theorem after (N K e : Nat) (ts : List Nat) :
    windows N K (lostMenu ts e) ↔ robust N K e ts := by
  constructor
  · intro ok i cap
    let p := hit N i (i+K)
    let kept := ts.filter fun t => !(p t)
    by_cases lt : e<(ts.filter p).length
    · exact lt
    have h : lostMenu ts e kept :=
      ⟨List.filter_sublist,by have := lengths p ts;dsimp only [kept];omega⟩
    obtain ⟨t,inside,cross⟩ := ok kept h i cap
    have no : (!(p t))=true := (List.mem_filter.mp inside).2
    have yes : p t=true := hit_iff.mpr cross
    simp [yes] at no
  · rintro ok xs ⟨sub,lim⟩ i cap
    let p := hit N i (i+K)
    apply Classical.byContradiction;intro miss
    have keep : xs.filter (fun t => !(p t))=xs := by
      apply List.filter_eq_self.mpr
      intro t mem
      cases h : p t
      · rfl
      exact (miss ⟨t,mem,hit_iff.mp h⟩).elim
    have le := (sub.filter (fun t => !(p t))).length_le
    rw [keep] at le
    have count := lengths p ts
    have lower : e<(ts.filter p).length := ok i cap
    omega

theorem erasures (N K e : Nat) (ts : List Nat) (pos : 0<K) :
    offered N K (lostMenu ts e) ↔ robust N K e ts := by rw [windowPrice N K _ pos,after]

def locate (N K : Nat) (ts xs : List Nat) (z : Nat) :=
  (List.range N).find? fun i => decide (score N ts i=xs.sum) && decide (i%K=z)
theorem restore (h : readable N K menu) (use : menu ts) (lt : i<N)
    (perm : xs.Perm (trace N ts i)) :
    locate N K ts xs (i%K)=some i := by
  unfold locate
  have eq : score N ts i=xs.sum := perm.sum_nat.symm
  cases ans : (List.range N).find? (fun j => decide (score N ts j=xs.sum) && decide (j%K=i%K)) with
  | none =>
    have bad := List.find?_eq_none.mp ans i (List.mem_range.mpr lt)
    simp [eq] at bad
  | some j =>
    have good := List.find?_some ans
    simp at good
    have bound := List.mem_range.mp (List.mem_of_find?_eq_some ans)
    exact congrArg some (h ts use j i bound lt (good.1.trans eq.symm) good.2)

theorem restored (ok : robust N K e ts) (pos : 0<K) (loss : lostMenu ts e xs)
    (lt : i<N) (ys : List Nat) (order : ys.Perm (trace N xs i)) :
    locate N K xs ys (i%K)=some i :=
  restore (usable pos ((after N K e ts).mpr ok)) loss lt order

end Lift

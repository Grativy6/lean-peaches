import MissingTick

namespace Lift
def ticks := [0,4,8,12,16,20]
def posted (K : Nat) := offered 12 K (lostMenu ticks 1)
def hidden (K : Nat) :=
  ∃ label : Tag, (∀ i,i<12 → label i<K) ∧
  ∀ xs ys,lostMenu ticks 1 xs → lostMenu ticks 1 ys → ∀ i j, i<12 → j<12 →
    trace 12 xs i=trace 12 ys j → label i=label j → i=j
def blindRead (label : Tag) :=
  ∀ xs ys,lostMenu ticks 1 xs → lostMenu ticks 1 ys → ∀ i j, i<12 → j<12 →
    score 12 xs i=score 12 ys j → label i=label j → i=j

theorem resilient : robust 12 4 1 ticks := by
  have proof : ∀ i : Fin 8, 1<(ticks.filter (hit 12 i.val (i.val+4))).length := by
    decide +kernel
  intro i hi
  exact proof ⟨i,by omega⟩

theorem postedPrice (K : Nat) : posted K ↔ 4≤K := by
  constructor
  · intro ok
    by_cases win : 4≤K
    · exact win
    obtain ⟨t,mem,p,q⟩ := needed ok ticks ⟨List.Sublist.refl _,by simp⟩ 0 (by omega)
    simp [ticks] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · intro h
    apply (windowPrice _ _ _ (by omega : 0<K)).mpr
    intro xs lost i hi
    obtain ⟨t,mem,p,q⟩ := (after _ _ _ _).mpr resilient xs lost i (by omega)
    exact ⟨t,mem,p,by omega⟩

def remaining (i : Nat) := if i<4 then [4,8,12,16,20] else [0,4,8,12,16]
def shared := [0,0,1,1,1]
theorem veil (i : Nat) (lt : i<8) :
    lostMenu ticks 1 (remaining i) ∧ trace 12 (remaining i) i=shared := by
  have bad : ∀ j : Fin 8, trace 12 (remaining j.val) j.val=shared := by decide +kernel
  refine ⟨?_,bad ⟨i,lt⟩⟩
  unfold remaining ticks;split
  · exact ⟨.cons _ (.refl _),by decide⟩
  exact ⟨.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
    (.cons_cons _ (.cons _ .slnil))))),by decide⟩

theorem shrink {xs ts : List Nat} {N i M : Nat} (sub : xs.Sublist ts)
    (bound : ∀ t,t∈ts → meter N t i≤M) :
    score N xs i≤score N ts i ∧
    score N ts i+M*xs.length≤score N xs i+M*ts.length := by
  induction sub with
  | slnil => simp [score,trace]
  | @cons l r t sub ih =>
    obtain ⟨a,b⟩ := ih (fun u hu => bound _ (List.mem_cons_of_mem _ hu))
    have val := bound t (by simp)
    rw [show score N (t::r) i=meter N t i+score N r i by rfl,List.length_cons,Nat.mul_succ]
    omega
  | @cons_cons l r t sub ih =>
    obtain ⟨a,b⟩ := ih (fun u hu => bound _ (List.mem_cons_of_mem _ hu))
    rw [show score N (t::r) i=meter N t i+score N r i by rfl,
        show score N (t::l) i=meter N t i+score N l i by rfl,
        List.length_cons,List.length_cons,Nat.mul_succ,Nat.mul_succ]
    omega

theorem band {xs : List Nat} {i : Nat} (loss : lostMenu ticks 1 xs) (hi : i<12) :
    (i<4 → score 12 xs i≤3) ∧ (8≤i → 5≤score 12 xs i) := by
  have small : ∀ i : Fin 4, score 12 ticks i.val=3 := by decide +kernel
  have large : ∀ i : Fin 12,8≤i.val → score 12 ticks i.val=7 := by decide +kernel
  have ceil (t : Nat) (mem : t∈ticks) : meter 12 t i≤2 := by
    simp [ticks] at mem;unfold meter;rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨low,high⟩ := shrink loss.1 ceil
  have count := loss.2
  constructor
  · intro h;exact Nat.le_trans low (Nat.le_of_eq (small ⟨i,h⟩))
  intro h
  have val : score 12 ticks i=7 := large ⟨i,hi⟩ h
  omega

theorem blind : blindRead (fun i => i%8) := by
  intro xs ys x y i j hi hj eq modEq
  change i%8=j%8 at modEq
  obtain ⟨a,b⟩ := band x hi
  obtain ⟨c,d⟩ := band y hj
  omega

theorem hiddenPrice (K : Nat) : hidden K ↔ 8≤K := by
  constructor
  · rintro ⟨label,fit,ok⟩
    by_cases h : 8≤K
    · exact h
    exfalso
    apply ceiling (K:=K) (label:=label)
    · intro i le;apply fit;omega
    intro i j li lj same
    obtain ⟨a,b⟩ := veil i (by omega)
    obtain ⟨c,d⟩ := veil j (by omega)
    exact ok _ _ a c i j (by omega) (by omega) (b.trans d.symm) same
  · intro le
    refine ⟨fun i => i%8,fun i _ => Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) le,?_⟩
    intro xs ys x y i j hi hj eq
    exact blind xs ys x y i j hi hj (congrArg List.sum eq)
end Lift

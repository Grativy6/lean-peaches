import Question

/-!
# Two valid histories and a genuine tie
The arrays below contain squares for convenience. The packets themselves
are the nonnegative square roots, exactly as in the two experiments.
-/

noncomputable section
open Finset HistorySimplex HiddenSimplex
open GeometricParity (Table Probe edges cuts liftCuts)
open EightReadings (Near Packet)
namespace WhichQuestion

abbrev Drawing := Mark 4 → Space 6

/-- Strictly positive first three cut coordinates keep the tetrahedron
nondegenerate. Only the shared AB coordinate is used in the second lift. -/
noncomputable def left : Drawing := liftCuts ![17,7,47,0,0,0]
noncomputable def right : Drawing := liftCuts ![16,6,47,1,0,0]
noncomputable def tie : Drawing := liftCuts ![17,7,45,0,0,0]

noncomputable def x : Table := ![24,64,17,54,7,47]
noncomputable def y : Table := ![22,64,17,54,7,47]
noncomputable def tied : Table := ![24,62,17,52,7,45]
noncomputable def received : Packet := roots ![22,64,17,54,7,47,71,797]

theorem left_table : edges left = x := by
  rw [left, GeometricParity.realize _ (by intro i; fin_cases i <;> norm_num)]
  funext i
  fin_cases i <;> simp [cuts,x] <;> norm_num

theorem right_table : edges right = y := by
  rw [right, GeometricParity.realize _ (by intro i; fin_cases i <;> norm_num)]
  funext i
  fin_cases i <;> simp [cuts,y] <;> norm_num

theorem tie_table : edges tie = tied := by
  rw [tie, GeometricParity.realize _ (by intro i; fin_cases i <;> norm_num)]
  funext i
  fin_cases i <;> simp [cuts,tied] <;> norm_num

theorem different_tables : x ≠ y := by
  intro eq
  have h := congrFun eq 0
  norm_num [x,y] at h

theorem porch_formula (z : Fin 4 → ℤ) (p : Drawing) :
    original z false p =
      roots ![edges p 0,edges p 1,edges p 2,edges p 3,edges p 4,edges p 5,
        EightReadings.first (edges p), OneLie.lastSquare (edges p)] := by
  rw [actual]
  apply congrArg roots
  funext i
  cases i using Fin.lastCases with
  | last =>
    simp only [squares,Bool.false_eq_true,if_false,OneLie.word,Fin.snoc_last]
    rfl
  | cast j =>
    simp only [squares,Bool.false_eq_true,if_false,OneLie.word,Fin.snoc_castSucc,
      ← EightReadings.extend]
    fin_cases j <;> simp [EightReadings.encode,Fin.castSucc]

theorem dust_formula (z : Fin 4 → ℤ) (p : Drawing) :
    original z true p =
      roots ![edges p 0,edges p 1,edges p 2,edges p 3,edges p 4,edges p 5,
        EightReadings.first (edges p), EightReadings.second (edges p)] := by
  rw [actual]
  rfl

theorem left_packet (z : Fin 4 → ℤ) :
    original z false left = roots ![24,64,17,54,7,47,71,797] := by
  rw [porch_formula,left_table]
  simp [x,EightReadings.first,OneLie.lastSquare]
  norm_num

theorem right_packet (z : Fin 4 → ℤ) :
    original z true right = roots ![22,64,17,54,7,47,73,797] := by
  rw [dust_formula,right_table]
  simp [y,EightReadings.first,EightReadings.second]
  norm_num

theorem identical_clean (z : Fin 4 → ℤ) :
    original z false tie = original z true tie := by
  rw [porch_formula,dust_formula,tie_table]
  have h : OneLie.lastSquare tied = EightReadings.second tied := by
    simp [tied,OneLie.lastSquare,EightReadings.second]
    norm_num
  rw [h]

theorem different_last (z : Fin 4 → ℤ) :
    original z false left ≠ original z true left := by
  intro eq
  have h := congrArg (fun t : Packet => t 7 ^ 2) eq
  change original z false left 7 ^ 2 = original z true left 7 ^ 2 at h
  rw [packet_sq,packet_sq,left_table] at h
  have k : OneLie.lastSquare x = EightReadings.second x := by
    change OneLie.word x (Fin.last 7) = EightReadings.encode x (Fin.last 7) at h
    rw [OneLie.word, Fin.snoc_last] at h
    exact h
  simp [x,OneLie.lastSquare,EightReadings.second] at k
  norm_num at k

theorem porch_possible (z : Fin 4 → ℤ) : Near received (original z false left) := by
  rw [left_packet]
  have eq (i : Fin 8) (hi : i ≠ 0) :
      received i = roots ![24,64,17,54,7,47,71,797] i := by
    fin_cases i <;> simp +decide [received,roots] at hi ⊢
  intro i j a b
  exact (Classical.byContradiction fun h => a (eq i h) : i = 0).trans
    (Classical.byContradiction fun h => b (eq j h) : j = 0).symm

theorem dust_possible (z : Fin 4 → ℤ) : Near received (original z true right) := by
  rw [right_packet]
  have eq (i : Fin 8) (hi : i ≠ 6) :
      received i = roots ![22,64,17,54,7,47,73,797] i := by
    fin_cases i <;> simp +decide [received,roots] at hi ⊢
  intro i j a b
  exact (Classical.byContradiction fun h => a (eq i h) : i = 6).trans
    (Classical.byContradiction fun h => b (eq j h) : j = 6).symm

/-- The old decoders can each be right under their own source hypothesis. -/
theorem rival_repairs (z : Fin 4 → ℤ) :
    interpret z false received = x ∧ interpret z true received = y :=
  ⟨(interpret_correct z false left received (porch_possible z)).trans left_table,
   (interpret_correct z true right received (dust_possible z)).trans right_table⟩

/-- Agreement on just the requested output is the exact test for a
determinate answer here. Quantify over all realizable explanations. -/
def Forced {A : Type} (z : Fin 4 → ℤ) (claim : Table → A) (v : A) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Bool) (p : Mark 4 → E), Near received (original z b p) → claim (edges p) = v

theorem forced_iff {A : Type} (z : Fin 4 → ℤ) (claim : Table → A) (v : A) :
    Forced z claim v ↔ claim x = v ∧ claim y = v := by
  constructor
  · intro h
    exact ⟨left_table ▸ h false left (porch_possible z),
      right_table ▸ h true right (dust_possible z)⟩
  · rintro ⟨hx,hy⟩ E _ _ b p h
    rw [← interpret_correct z b p received h]
    cases b
    · rwa [(rival_repairs z).1]
    · rwa [(rival_repairs z).2]

theorem invariant_AC (z : Fin 4 → ℤ) : Forced z (fun t => t 1) 64 := by
  rw [forced_iff]
  norm_num [x,y]

theorem threshold (z : Fin 4 → ℤ) :
    (¬ ∃ v : Prop, Forced z (fun t => t 0 ≤ 23) v) := by
  rintro ⟨v,h⟩
  rw [forced_iff] at h
  have e := h.1.trans h.2.symm
  norm_num [x,y] at e

/-- Exactly which proposed measurements remain answerable. -/
theorem query_iff (z : Fin 4 → ℤ) (w : Probe) :
    (∃ v, Forced z (fun t => GeometricParity.row w t) v) ↔
      w.a 0 = w.b 0 ∨ w.a 1 = w.b 1 := by
  have gap : GeometricParity.row w x - GeometricParity.row w y =
      -2 * ((w.a 0 : ℝ) - w.b 0) * ((w.a 1 : ℝ) - w.b 1) := by
    simp [GeometricParity.row,x,y]
    ring
  simp only [forced_iff]
  have h : GeometricParity.row w x = GeometricParity.row w y ↔
      w.a 0 = w.b 0 ∨ w.a 1 = w.b 1 := by
    rw [← sub_eq_zero, gap]
    simp [mul_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨_,u,v⟩
    exact h.mp (u.trans v.symm)
  · exact fun e => ⟨_, h.mpr e,rfl⟩

end WhichQuestion

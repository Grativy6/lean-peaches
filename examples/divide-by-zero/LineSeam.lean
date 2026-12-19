import RingSeam

/- A line is the pair of opposite unit headings, with the quotient
   topology. An end selector is a right inverse to forgetting orientation. -/
noncomputable section
namespace LineSeam
open Filter Topology RingSeam

def unoriented : Setoid Circle where
  r z w := z = w ∨ z = -w
  iseqv := by
    constructor
    · exact fun _ => Or.inl rfl
    · rintro x y (e|e)
      · exact Or.inl e.symm
      · exact Or.inr (by rw [e,neg_neg])
    · rintro x y z (e|e) (f|f)
      · exact Or.inl (e.trans f)
      · exact Or.inr (e.trans f)
      · exact Or.inr (by rw [e,f])
      · exact Or.inl (by rw [e,f,neg_neg])

abbrev Line := Quotient unoriented
def line (z : Circle) : Line := Quotient.mk unoriented z

theorem line_eq (z w : Circle) : line z = line w ↔ z = w ∨ z = -w := Quotient.eq

theorem opposite (z : Circle) : line (-z) = line z := (line_eq _ _).mpr (.inr rfl)

theorem project_cont : Continuous line := continuous_quotient_mk' (s:=unoriented)

theorem project_open : IsOpenMap line := by
  intro s hs
  have e : line ⁻¹' (line '' s) = s ∪ (fun z : Circle => -z) ⁻¹' s := by
    ext z
    constructor
    · rintro ⟨w,hw,ew⟩
      rcases (line_eq w z).mp ew with rfl|rfl
      · exact .inl hw
      · exact .inr hw
    · rintro (h|h)
      · exact ⟨z,h,rfl⟩
      · exact ⟨-z,h,opposite z⟩
  change IsOpen[TopologicalSpace.coinduced line inferInstance] (line '' s)
  rw [isOpen_coinduced,e]
  exact hs.union (hs.preimage continuous_neg)

theorem at_line {s : Line → Circle} (z : Circle) :
    ContinuousAt s (line z) ↔ ContinuousAt (s ∘ line) z := by
  change Tendsto s (𝓝 (line z)) (𝓝 (s (line z))) ↔
    Tendsto (s ∘ line) (𝓝 z) (𝓝 (s (line z)))
  rw [← project_open.map_nhds_eq (project_cont.continuousAt (x:=z)), tendsto_map'_iff]

def Selects (s : Line → Circle) : Prop := ∀ l, line (s l) = l

def code (s : Line → Circle) (z : Circle) : Bool := by
  classical
  exact decide (s (line z) = z)

theorem code_true (s : Line → Circle) (z : Circle) :
    code s z = true ↔ s (line z) = z := by simp [code]

theorem code_valid {s : Line → Circle} (h : Selects s) : separates (code s) := by
  intro z
  have hn := Circle.neg_ne_self z
  rcases (line_eq (s (line z)) z).mp (h (line z)) with e|e
  · simp [code,opposite,e,Ne.symm hn]
  · simp [code,opposite,e,hn]

def read (s : Line → Circle) (l : Line) (b : Bool) : Circle :=
  if b then s l else -s l

theorem exact_reader {s : Line → Circle} (h : Selects s) (z : Circle) :
    read s (line z) (code s z) = z := by
  rcases (line_eq (s (line z)) z).mp (h (line z)) with e|e
  · simp [read,code,e]
  · simp [read,code,e,Circle.neg_ne_self]

/-- If the chosen end varies continuously, the comparison bit is locally
    constant. This is where the separation of the two ends matters. -/
theorem code_at {s : Line → Circle} (h : Selects s) {z : Circle}
    (hs : ContinuousAt s (line z)) : ContinuousAt (code s) z := by
  have hc := (at_line z).mp hs
  rcases (line_eq (s (line z)) z).mp (h (line z)) with e|e
  · have ne : (s ∘ line) z ≠ -z := by rw [Function.comp_apply,e]; exact (Circle.neg_ne_self z).symm
    apply (continuousAt_const (y:=true)).congr
    filter_upwards [(hc.ne_iff_eventually_ne continuous_neg.continuousAt).mp ne] with w hw
    exact ((code_true s w).mpr (((line_eq _ w).mp (h (line w))).resolve_right hw)).symm
  · have ne : (s ∘ line) z ≠ z := by rw [Function.comp_apply,e]; exact Circle.neg_ne_self z
    apply (continuousAt_const (y:=false)).congr
    filter_upwards [(hc.ne_iff_eventually_ne continuousAt_id).mp ne] with w hw
    exact (Bool.eq_false_iff.mpr (fun g => hw ((code_true s w).mp g))).symm

theorem no_global_choice {s : Line → Circle} (h : Selects s) :
    ∃ l, ¬ ContinuousAt s l := by
  obtain ⟨z,hz,_⟩ := unavoidable (code_valid h)
  exact ⟨line z, fun g => hz (code_at h g)⟩

def turn (p z : Circle) := if flag p z then z else -z

theorem turn_neg (p z : Circle) : turn p (-z) = turn p z := by
  have e := Bool.eq_not_of_ne (flag_correct p z)
  unfold turn
  rw [e]
  cases flag p z <;> simp

def pick (p : Circle) : Line → Circle :=
  Quotient.lift (turn p) (by
    intro z w h
    rcases (show z = w ∨ z = -w from h) with e | e
    · rw [e]
    · rw [e, turn_neg])

theorem pick_valid (p : Circle) : Selects (pick p) := by
  intro l
  refine Quotient.inductionOn l (fun z => ?_)
  change line (turn p z) = line z
  unfold turn
  split
  · rfl
  · exact opposite z

theorem pick_code (p : Circle) : code (pick p) = flag p := by
  classical
  funext z
  change decide (turn p z = z) = flag p z
  unfold turn
  cases flag p z <;> simp [Circle.neg_ne_self]

theorem pick_off {p z : Circle} (hne : line z ≠ line p) :
    ContinuousAt (pick p) (line z) := by
  apply (at_line z).mpr
  have hg : ContinuousAt (flag p) z := regular_off (fun hz =>
    hne ((line_eq _ _).mpr ((on_diameter _ _).mp hz)))
  have hfix : ∀ᶠ w in 𝓝 z, flag p w = flag p z :=
    hg.preimage_mem_nhds (isOpen_discrete _ |>.mem_nhds (Set.mem_singleton (flag p z)))
  change ContinuousAt (turn p) z
  cases e : flag p z
  · apply continuous_neg.continuousAt.congr
    filter_upwards [hfix] with w hw
    simp [turn,hw,e]
  · apply continuousAt_id.congr
    filter_upwards [hfix] with w hw
    simp [turn,hw,e]

/-- For any requested unoriented line, there is a selector whose
    discontinuity set is exactly that singleton, still decoding at it. -/
theorem anywhere (target : Line) :
    ∃ s : Line → Circle, Selects s ∧
      (∀ z, read s (line z) (code s z) = z) ∧
      (∀ l, ¬ ContinuousAt s l ↔ l = target) := by
  refine Quotient.inductionOn target (fun p => ?_)
  refine ⟨pick p, pick_valid p, exact_reader (pick_valid p), ?_⟩
  intro l
  refine Quotient.inductionOn l (fun z => ?_)
  change ¬ContinuousAt (pick p) (line z) ↔ line z = line p
  constructor
  · intro bad
    exact by_contra (fun ne => bad (pick_off ne))
  · intro same cont
    have good := code_at (pick_valid p) cont
    rw [pick_code] at good
    exact ((exactly_there p z).mpr ((line_eq z p).mp same)) good

end LineSeam

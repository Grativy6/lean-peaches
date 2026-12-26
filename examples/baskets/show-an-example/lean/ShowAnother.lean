import RunNames

/-! A public witness is guaranteed to be another admissible case.
    Count possibilities only. No assumptions on probabilities. -/
namespace ShowAnother
open RunNames

abbrev Rule := Bool → Nat → Nat
def someRule (p : Rule → Prop) := ∃ f, p f
def someBit (p : Bool → Prop) := ∃ b, p b
def less (i j : Nat) := decide (i<j)
def eight := 8
def sixteen := 16
def skip (k i : Nat) := if i<k then i else i+1

def Many : Nat → Nat → (Nat → Prop) → Prop :=
fun n k p => someMap (fun f => both (both (Fits k n f) (Separate k f))
  (allN (fun i => implies (ltN i k) (p (f i)))))

def Legal : Nat → (Nat → Nat) → Prop :=
fun n f => allN (fun x => implies (ltN x n) (both (ltN (f x) n) (neN (f x) x)))

def Visible : Nat → Nat → (Nat → Nat) → Prop :=
fun n k f => both (Legal n f) (allN (fun x => implies (ltN x n)
  (Many n k (fun y => eqN (f y) (f x)))))

def Fixed : Nat → Nat → Prop :=
fun n k => someMap (fun f => Visible n k f)

def Hidden : Nat → Nat → Rule → Prop :=
fun n k f => both (allB (fun b => Legal n (f b)))
  (allB (fun b => allN (fun x => implies (ltN x n)
    (Many n k (fun y => someBit (fun c => eqN (f c y) (f b x)))))))

def Unseen : Nat → Nat → Prop :=
fun n k => someRule (fun f => Hidden n k f)

def Partition : Nat → Nat → Nat :=
fun k x => choose (less x k) k zero

def Picker : Rule :=
fun b x => choose b (choose (sameN x one) zero one)
                      (choose (sameN x zero) one zero)

def SplitLaw : Prop :=
allN (fun n => allN (fun k => implies (ltN zero n)
  (iffP (Fixed n (successor k)) (leN (addN (successor k) (successor k)) n))))

def SkipLaw : Prop :=
allN (fun n => allN (fun x => implies (ltN x (successor n))
  (Many (successor n) n (fun y => neN y x))))

def PickerLaw : Prop :=
allN (fun n => Hidden (successor (successor n)) (successor n) Picker)

def HiddenLaw : Prop :=
allN (fun n => allN (fun k => implies (ltN zero n)
  (iffP (Unseen n (successor k)) (ltN (successor k) n))))

def VisibleLaw : Prop :=
allN (fun n => allB (fun b => allN (fun x =>
  implies (eqN (Picker b x) (Picker b (choose b one zero)))
    (implies (ltN x (successor (successor n))) (eqN x (choose b one zero))))))

def FirstLaw : Prop :=
both (Fixed three one) (both (deny (Fixed three two)) (Unseen three two))

def DeskLaw : Prop :=
both (Fixed seventeen eight)
  (both (deny (Fixed seventeen (successor eight))) (Unseen seventeen sixteen))

def EmptyLaw : Prop :=
allN (fun k => both (Fixed zero k) (Unseen zero k))

private theorem two_buckets {n k : Nat} {f : Nat → Nat} (ok : Visible n k f)
    (positive : 0<n) : k+k≤n := by
  have move := ok.1 0 positive
  have ne := (ok.1 (f 0) move.1).2
  obtain ⟨g,⟨gs,gi⟩,ge⟩ := ok.2 0 positive
  obtain ⟨h,⟨hs,hi⟩,he⟩ := ok.2 _ move.1
  have diff (i j : Nat) (a : i<k) (b : j<k) : g i ≠ h j := by
    intro eq
    exact ne (Eq.trans (Eq.symm (he j b)) (Eq.trans (congrArg f eq.symm) (ge i a)))
  let put := fun i => if i<k then g i else h (i-k)
  have fits : Fits (k+k) n put := by
    intro i bi
    unfold put
    unfold ltN at bi
    split
    · exact gs _ (by assumption)
    · exact hs _ (by unfold ltN;omega)
  have inj : Separate (k+k) put := by
    intro i j a b e
    change put i = put j at e
    unfold ltN at a b
    unfold eqN
    unfold put at e
    split at e <;> split at e
    · exact gi _ _ (by assumption) (by assumption) e
    · exact (diff _ _ (by assumption) (by omega) e).elim
    · exact (diff _ _ (by assumption) (by omega) e.symm).elim
    · have cut : i-k = j-k := hi _ _ (by unfold ltN;omega) (by unfold ltN;omega) e
      omega
  exact (capacity_law _ _).mp ⟨put,fits,(label_law _ _).mpr inj⟩

private theorem two_marks (n k : Nat) (pos : 0<k) (space : k+k≤n) : Visible n k (Partition k) := by
  have part (x : Nat) : Partition k x = if x<k then k else 0 := by
    simp [Partition,choose,less,zero]
  constructor
  · intro x _
    unfold both ltN neN
    rw [part]
    split <;> omega
  · intro x _
    by_cases h : x<k
    · refine ⟨fun i => i,⟨fun i hi => by change i < n;unfold ltN at hi;omega,fun _ _ _ _ e => e⟩,?_⟩
      intro i hi
      unfold ltN at hi
      simp [part,h,hi,eqN]
    · refine ⟨fun i => i+k,⟨fun i hi => by change i+k < n;unfold ltN at hi;omega,?_⟩,?_⟩
      · intro i j _ _ e
        exact Nat.add_right_cancel e
      · intro i _
        simp [part,h,eqN,show ¬i+k<k by omega]

theorem split_law : SplitLaw := by
  intro n k pos
  constructor
  · rintro ⟨f,h⟩
    exact two_buckets h pos
  · intro le
    exact ⟨_,two_marks n (k+1) (Nat.zero_lt_succ _) le⟩

private theorem skip_fits (n k x : Nat) (hx : x<n) (sp : k<n) :
    Many n k (fun i => i ≠ x) := by
  refine ⟨skip x,⟨?_,?_⟩,?_⟩
  · intro i hi
    unfold ltN at hi ⊢
    unfold skip
    split <;> omega
  · intro i j _ _ e
    unfold eqN at e ⊢
    unfold skip at e
    split at e <;> split at e <;> omega
  · intro i _
    unfold skip
    split <;> omega

theorem skip_law : SkipLaw := by
  intro n x hx
  exact skip_fits _ _ _ hx (Nat.lt_succ_self _)

private theorem picker_at_least (n k : Nat) (twoRows : 2 ≤ n) (room : k<n) :
    Hidden n k Picker := by
  have pair (b : Bool) (x : Nat) : (Picker b x = 0 ∨ Picker b x = 1) ∧ Picker b x ≠ x := by
    by_cases h : x=0 <;> by_cases g : x=1 <;> cases b <;>
      simp [Picker,sameN,choose,zero,one,h,g] <;> omega
  have good (b : Bool) (x : Nat) : Picker b x < n := by
    have := (pair b x).1
    omega
  constructor
  · exact fun b x _ => ⟨good b x,(pair b x).2⟩
  · intro b x _
    obtain ⟨g,r,c⟩ := skip_fits n k _ (good b x) room
    refine ⟨g,r,?_⟩
    intro i hi
    have ne := c i hi
    rcases (pair b x).1 with w|w
    · refine ⟨false,?_⟩
      rw [w] at ne
      unfold eqN
      rw [w]
      simp [Picker,choose,sameN,zero,ne]
    · refine ⟨true,?_⟩
      rw [w] at ne
      unfold eqN
      rw [w]
      simp [Picker,choose,sameN,one,ne]

theorem picker_law : PickerLaw := by
  intro n
  exact picker_at_least (n+1+1) (n+1) (by omega) (Nat.lt_succ_self _)

private theorem miss_one {n k x : Nat} (hx : x<n) (h : Many n k (fun y => y ≠ x)) : k<n := by
  obtain ⟨g,⟨gs,gi⟩,ge⟩ := h
  let tag := fun i => if i<k then g i else x
  have fits : Fits (k+1) n tag := by
    intro i _
    unfold tag
    split
    · exact gs _ (by assumption)
    · exact hx
  have inj : Separate (k+1) tag := by
    intro i j a b e
    change tag i = tag j at e
    unfold ltN at a b
    unfold eqN
    unfold tag at e
    split at e <;> split at e
    · exact gi _ _ (by assumption) (by assumption) e
    · exact (ge _ (by assumption) e).elim
    · exact (ge _ (by assumption) e.symm).elim
    · omega
  exact (capacity_law _ _).mp ⟨tag,fits,(label_law _ _).mpr inj⟩

theorem hidden_law : HiddenLaw := by
  intro n k pos
  constructor
  · rintro ⟨f,legal,privacy⟩
    obtain ⟨g,r,c⟩ := privacy off 0 pos
    refine miss_one (legal off 0 pos).1 ⟨g,r,?_⟩
    intro i hi e
    obtain ⟨b,w⟩ := c i hi
    exact (legal b _ (r.1 i hi)).2 (Eq.trans w e.symm)
  · intro high
    change k+1<n at high
    exact ⟨Picker,picker_at_least _ _ (by omega) high⟩

theorem visible_law : VisibleLaw := by
  intro _ b x e _
  by_cases h : x=0 <;> by_cases g : x=1 <;> cases b <;>
    simp [Picker,sameN,choose,zero,one,eqN,h,g] at e ⊢

theorem first_law : FirstLaw := by
  have low := split_law 3 0 (Nat.zero_lt_succ 2)
  have high := split_law 3 1 (Nat.zero_lt_succ 2)
  exact ⟨low.mpr (show 2≤3 by decide),
    fun h => (show ¬4≤3 by decide) (high.mp h),Picker,picker_law 1⟩

theorem desk_law : DeskLaw := by
  have low := split_law 17 7 (Nat.zero_lt_succ 16)
  have high := split_law 17 8 (Nat.zero_lt_succ 16)
  exact ⟨low.mpr (show 16≤17 by decide),
    fun h => (show ¬18≤17 by decide) (high.mp h),Picker,picker_law 15⟩

theorem empty_law : EmptyLaw := by
  intro k
  have legal (f : Nat → Nat) : Legal zero f := fun _ h => (Nat.not_lt_zero _ h).elim
  exact ⟨⟨fun _ => 0,legal _,fun _ h => (Nat.not_lt_zero _ h).elim⟩,
    ⟨Picker,fun _ => legal _,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩⟩

end ShowAnother

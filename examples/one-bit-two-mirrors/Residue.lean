import Std

/-!
On [1,3m-1], remove the two entries m and 2m. For any fixed symmetric
sum-free remainder, exactly the ordered pairs of distinct eligible colors
can complete it. Eligibility is checked entirely on the remainder.
-/
namespace MirrorResidue

def SumFree (m : Nat) (c : Nat → Nat) : Prop :=
  ∀ x y : Nat, 0 < x → 0 < y → x + y < 3*m → c x = c y → c x ≠ c (x+y)

def Ordinary (m x : Nat) : Prop :=
  0 < x ∧ x < 3*m ∧ x ≠ m ∧ x ≠ 2*m

def Reflects (m : Nat) (c : Nat → Nat) : Prop :=
  ∀ x, Ordinary m x → c x = c (3*m-x)

def PartialOK (m : Nat) (c : Nat → Nat) : Prop :=
  ∀ x y, Ordinary m x → Ordinary m y → Ordinary m (x+y) →
    c x = c y → c x ≠ c (x+y)

/-- No two ordinary positions of this color differ by m or 2m.
These are exactly the positive multiples of m below 3m. -/
def Eligible (m : Nat) (c : Nat → Nat) (a : Nat) : Prop :=
  ∀ x y, Ordinary m x → Ordinary m y → (x+m = y ∨ x+2*m = y) →
    c x = a → c y ≠ a

def fill (m : Nat) (c : Nat → Nat) (a b x : Nat) : Nat :=
  if x = m then a else if x = 2*m then b else c x

variable {m : Nat} {c : Nat → Nat} {a b : Nat}

theorem ordinary_reflect {x : Nat} (h : Ordinary m x) : Ordinary m (3*m-x) := by
  unfold Ordinary at *
  omega

theorem fill_ordinary {x : Nat} (h : Ordinary m x) :
    fill m c a b x = c x := by
  simp [fill, h.2.2.1, h.2.2.2]

private theorem both_excluded (hm : 0 < m) (hs : Reflects m c)
    (hf : SumFree m (fill m c a b)) {x y : Nat}
    (hx : Ordinary m x) (hy : Ordinary m y) (hd : x+m=y ∨ x+2*m=y)
    (he : c x = c y) : c x ≠ a ∧ c x ≠ b := by
  have f1 : fill m c a b m = a := by simp [fill]
  have f2 : fill m c a b (2*m) = b := by simp [fill, show 2*m ≠ m by omega]
  have hxr := hx.1
  have hyr := hy.2.1
  have hr := ordinary_reflect hy
  have A : fill m c a b x = c x := fill_ordinary hx
  have B : fill m c a b y = c x := (fill_ordinary hy).trans he.symm
  have C : fill m c a b (3*m-y) = c x :=
    (fill_ordinary hr).trans ((hs y hy).symm.trans he.symm)
  have D (d : Nat) (hdp : 0 < d) (hxy : x+d=y) :
      c x ≠ fill m c a b d := by
    intro h
    exact hf x d hxr hdp (by omega) (A.trans h) (by rw [hxy, A, B])
  have S (d : Nat) (hxy : x+(3*m-y)=d) :
      c x ≠ fill m c a b d := by
    intro h
    exact hf x (3*m-y) hxr hr.1 (by omega) (A.trans C.symm) (by rw [hxy, A, h])
  have E : c x ≠ fill m c a b m ∧ c x ≠ fill m c a b (2*m) → c x ≠ a ∧ c x ≠ b := by rw [f1, f2]; exact id
  apply E
  rcases hd with h | h
  · exact ⟨D m hm h, S (2*m) (by omega)⟩
  · exact ⟨S m (by omega), D (2*m) (by omega) h⟩

private theorem one_ordinary_summand (hm : 0 < m) (hs : Reflects m c)
    (hp : PartialOK m c) (ha : Eligible m c a) (hb : Eligible m c b)
    {x y : Nat} (hx : Ordinary m x) (hy : 0 < y) (hz : x+y < 3*m)
    (he : fill m c a b x = fill m c a b y)
    (he' : fill m c a b x = fill m c a b (x+y)) : False := by
  rw [fill_ordinary hx] at he he'
  have f1 : fill m c a b m = a := by simp [fill]
  have f2 : fill m c a b (2*m) = b := by simp [fill, show 2*m ≠ m by omega]
  have hx' := hx
  unfold Ordinary at hx'
  by_cases sy : y = m ∨ y = 2*m
  · have hxy : Ordinary m (x+y) := by unfold Ordinary; omega
    rw [fill_ordinary hxy] at he'
    rcases sy with h | h
    · rw [h, f1] at he
      exact ha x (x+y) hx hxy (by omega) he (he'.symm.trans he)
    · rw [h, f2] at he
      exact hb x (x+y) hx hxy (by omega) he (he'.symm.trans he)
  have yo : Ordinary m y := by unfold Ordinary; omega
  rw [fill_ordinary yo] at he
  by_cases sz : x+y = m ∨ x+y = 2*m
  · have hr := ordinary_reflect yo
    have hxy := he.trans (hs y yo)
    rcases sz with h | h
    · rw [h, f1] at he'
      exact ha x (3*m-y) hx hr (by omega) he' (hxy.symm.trans he')
    · rw [h, f2] at he'
      exact hb x (3*m-y) hx hr (by omega) he' (hxy.symm.trans he')
  have zo : Ordinary m (x+y) := by unfold Ordinary; omega
  rw [fill_ordinary zo] at he'
  exact hp x y hx yo zo he he'

theorem completion_iff (hm : 0 < m) (hs : Reflects m c) (hp : PartialOK m c) :
    SumFree m (fill m c a b) ↔ a ≠ b ∧ Eligible m c a ∧ Eligible m c b := by
  constructor
  · intro hf
    have h := hf m m hm hm (by omega) rfl
    rw [show m + m = 2*m by omega] at h
    simp [fill, show 2*m ≠ m by omega] at h
    refine ⟨h, ?_, ?_⟩
    · intro x y hx hy hd he he'
      exact (both_excluded hm hs hf hx hy hd (he.trans he'.symm)).1 he
    · intro x y hx hy hd he he'
      exact (both_excluded hm hs hf hx hy hd (he.trans he'.symm)).2 he
  · rintro ⟨hne, ha, hb⟩ x y hx hy hz he he'
    by_cases ox : Ordinary m x
    · exact one_ordinary_summand hm hs hp ha hb ox hy hz he he'
    by_cases oy : Ordinary m y
    · rw [Nat.add_comm] at he' hz
      exact one_ordinary_summand hm hs hp ha hb oy hx hz he.symm (he.symm.trans he')
    unfold Ordinary at ox oy
    have hx' : x = m := by omega
    have hz' : x+y = 2*m := by omega
    rw [hz', hx'] at he'
    simp [fill, show 2*m ≠ m by omega, hne] at he'

theorem swap_iff (hm : 0 < m) (hs : Reflects m c) (hp : PartialOK m c) :
    SumFree m (fill m c a b) ↔ SumFree m (fill m c b a) := by
  rw [completion_iff hm hs hp, completion_iff hm hs hp]
  exact ⟨fun ⟨h, f, g⟩ => ⟨Ne.symm h, g, f⟩, fun ⟨h, f, g⟩ => ⟨Ne.symm h, g, f⟩⟩

/-- The two orders of a known pair. The bit does not choose other positions. -/
def orient (m : Nat) (c : Nat → Nat) (a b : Nat) (flip : Bool) :=
  if flip then fill m c b a else fill m c a b

theorem either_orientation_valid (hm : 0 < m) (hs : Reflects m c)
    (hp : PartialOK m c) (hne : a ≠ b) (ha : Eligible m c a)
    (hb : Eligible m c b) (flip : Bool) : SumFree m (orient m c a b flip) := by
  have h : SumFree m (fill m c a b) := (completion_iff hm hs hp).mpr ⟨hne, ha, hb⟩
  cases flip
  · exact h
  · exact (swap_iff hm hs hp).mp h

/-- An arbitrary message scheme recovers the whole coloring exactly when
it distinguishes the two orientations. -/
theorem orientation_recovery_iff {Msg : Type} (hne : a ≠ b) (send : Bool → Msg) :
    (∃ read : Msg → Nat → Nat, ∀ t, read (send t) = orient m c a b t) ↔
    send false ≠ send true := by
  constructor
  · rintro ⟨read, hr⟩ same
    have h := hr false
    rw [same,hr true] at h
    have he := congrFun h m
    simp [orient,fill] at he
    exact hne he.symm
  · intro h
    classical
    refine ⟨fun msg => if msg = send false then orient m c a b false
      else orient m c a b true, ?_⟩
    intro t
    cases t <;> simp [Ne.symm h]

theorem one_bit_enough (hne : a ≠ b) :
    ∃ read : Bool → Nat → Nat, ∀ t, read t = orient m c a b t :=
  (orientation_recovery_iff hne (fun x => x)).mpr (by decide)

theorem zero_bits_impossible (hne : a ≠ b) :
    ¬ ∃ read : Unit → Nat → Nat, ∀ t, read () = orient m c a b t := by
  intro h
  exact (orientation_recovery_iff (m:=m) (c:=c) hne (fun _ => ())).mp h rfl

end MirrorResidue

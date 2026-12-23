import Std

/-!
# One bit, two mirrors
Christopher D. Pang with Hearthline · December 2026

The source is self-contained and checked in Lean 4.24.0.
Search for fixed_prefix_minimum, unique_completion, global_reduction.
The separate proof about walks is in the companion kit.
-/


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


namespace MirrorResidue
variable {m : Nat} {c : Nat → Nat}

/-- If any three eligible colors are available, even two bits cannot
recover the orientation and the selected pair simultaneously. -/
def PairDecoder (m : Nat) (c : Nat → Nat) (allowed : Nat → Prop) (Message : Type) : Prop :=
  ∃ read : Message → Nat → Nat, ∀ a b, allowed a → allowed b → SumFree m (fill m c a b) →
    ∃ msg, read msg = fill m c a b

private theorem pigeon (u v w x y : Bool × Bool) :
    u=v ∨ u=w ∨ u=x ∨ u=y ∨ v=w ∨ v=x ∨ v=y ∨ w=x ∨ w=y ∨ x=y := by
  obtain ⟨u1,u2⟩ := u
  obtain ⟨v1,v2⟩ := v
  obtain ⟨w1,w2⟩ := w
  obtain ⟨x1,x2⟩ := x
  obtain ⟨y1,y2⟩ := y
  revert u1 u2 v1 v2 w1 w2 x1 x2 y1 y2
  decide +kernel

theorem three_eligible_obstruct_two_bits (hm : 0 < m)
    (hs : Reflects m c) (hp : PartialOK m c) {a b d : Nat}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : Eligible m c a) (hb : Eligible m c b) (hd : Eligible m c d)
    {allowed : Nat → Prop} (aa : allowed a) (ab : allowed b) (ad : allowed d) :
    ¬PairDecoder m c allowed (Bool × Bool) := by
  rintro ⟨r, ok⟩
  have obtain_pair (i j : Nat) (ai : allowed i) (aj : allowed j) (hne : i ≠ j) (hi : Eligible m c i)
      (hj : Eligible m c j) : ∃ msg, r msg m = i ∧ r msg (2*m) = j := by
    obtain ⟨msg, e⟩ := ok i j ai aj ((completion_iff hm hs hp).mpr ⟨hne,hi,hj⟩)
    exact ⟨msg, by simp [e,fill,show 2*m ≠ m by omega]⟩
  obtain ⟨u, u₁,u₂⟩ := obtain_pair a b aa ab hab ha hb
  obtain ⟨v, v₁,v₂⟩ := obtain_pair a d aa ad had ha hd
  obtain ⟨w, w₁,w₂⟩ := obtain_pair b a ab aa (Ne.symm hab) hb ha
  obtain ⟨x, x₁,x₂⟩ := obtain_pair b d ab ad hbd hb hd
  obtain ⟨y, y₁,y₂⟩ := obtain_pair d a ad aa (Ne.symm had) hd ha
  rcases pigeon u v w x y with h|h|h|h|h|h|h|h|h|h <;> subst_vars <;> grind

def Among (a b d i : Nat) := i = a ∨ i = b ∨ i = d

theorem three_bits_for_three (m : Nat) (c : Nat → Nat) (a b d : Nat) :
    ∃ read : Bool × Bool × Bool → Nat → Nat,
      ∀ i j, Among a b d i → Among a b d j → i ≠ j →
        ∃ msg, read msg = fill m c i j := by
  let read := fun q : Bool × Bool × Bool =>
    let u := if q.2.1 then b else a
    let v := if q.2.2 then d else b
    orient m c u v q.1
  refine ⟨read, ?_⟩
  intro i j hi hj h
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
  all_goals first
    | exact (h rfl).elim
    | exact ⟨(false,false,false), rfl⟩
    | exact ⟨(false,false,true), rfl⟩
    | exact ⟨(false,true,true), rfl⟩
    | exact ⟨(true,false,false), rfl⟩
    | exact ⟨(true,false,true), rfl⟩
    | exact ⟨(true,true,true), rfl⟩

/-- Even if the unordered pair itself is unknown, TWO bits are never
the minimum needed to recover every filling of a fixed symmetric core.
This holds for an arbitrary common palette, in particular for {0,...,5}. -/
theorem two_implies_one {allowed : Nat → Prop} (hm : 0 < m)
    (hs : Reflects m c) (hp : PartialOK m c)
    (h : PairDecoder m c allowed (Bool × Bool)) :
    PairDecoder m c allowed Bool := by
  by_cases existsPair : ∃ a b, allowed a ∧ allowed b ∧ SumFree m (fill m c a b)
  · obtain ⟨a,b,aa,ab,sf⟩ := existsPair
    obtain ⟨hab,ha,hb⟩ := (completion_iff hm hs hp).mp sf
    have two (d : Nat) (ad : allowed d) (hd : Eligible m c d) : d = a ∨ d = b := by
      by_cases da : d = a
      · exact Or.inl da
      by_cases db : d = b
      · exact Or.inr db
      exact (three_eligible_obstruct_two_bits hm hs hp hab (Ne.symm da)
        (Ne.symm db) ha hb hd aa ab ad h).elim
    refine ⟨orient m c a b, ?_⟩
    intro i j ai aj f
    obtain ⟨ne,ei,ej⟩ := (completion_iff hm hs hp).mp f
    rcases two i ai ei with rfl|rfl <;> rcases two j aj ej with rfl|rfl
    all_goals first
      | exact (ne rfl).elim
      | exact ⟨false,rfl⟩
      | exact ⟨true,rfl⟩
  · exact ⟨fun _ => c, fun a b aa ab hsf => (existsPair ⟨a,b,aa,ab,hsf⟩).elim⟩

theorem no_bit_fails_when_fillable {allowed : Nat → Prop} (hm : 0 < m)
    (hs : Reflects m c) (hp : PartialOK m c) {a b : Nat}
    (aa : allowed a) (ab : allowed b) (ok : SumFree m (fill m c a b)) :
    ¬ PairDecoder m c allowed Unit := by
  rintro ⟨read,h⟩
  obtain ⟨⟨⟩,u⟩ := h a b aa ab ok
  obtain ⟨⟨⟩,v⟩ := h b a ab aa ((swap_iff hm hs hp).mp ok)
  have e := congrFun (u.symm.trans v) m
  simp [fill] at e
  exact ((completion_iff hm hs hp).mp ok).1 e

end MirrorResidue

namespace MirrorResidue
/-- On 1 through 23, use residues modulo 8. The three used colors
each repeat with step 8. The other three colors are all eligible. -/
def demo (x : Nat) : Nat :=
  if x%2 = 1 then 0 else if x%4 = 2 then 1 else 2

theorem demo_specs :
    Reflects 8 demo ∧ PartialOK 8 demo ∧
    (∀ i, Eligible 8 demo i ↔ 3 ≤ i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold Ordinary at hx
    unfold demo
    repeat' first | omega | split at *
  · intro x y hx hy hz he h
    unfold Ordinary at *
    unfold demo at he h
    repeat' first | omega | split at *
  · intro i
    constructor
    · intro h
      have h₀ := h 1 9 (by unfold Ordinary; omega) (by unfold Ordinary; omega) (by omega)
      have h₁ := h 2 10 (by unfold Ordinary; omega) (by unfold Ordinary; omega) (by omega)
      have h₂ := h 4 12 (by unfold Ordinary; omega) (by unfold Ordinary; omega) (by omega)
      simp [demo] at h₀ h₁ h₂
      omega
    · intro h x y _ _ _ e
      unfold demo at e
      repeat' first | omega | split at *


theorem example23 :
    ¬ PairDecoder 8 demo (fun i => i < 6) (Bool × Bool) ∧
    PairDecoder 8 demo (fun i => i < 6) (Bool × Bool × Bool) := by
  obtain ⟨refl,ps,elig⟩ := demo_specs
  constructor
  · exact three_eligible_obstruct_two_bits (a:=3) (b:=4) (d:=5)
      (by decide) refl ps (by decide) (by decide) (by decide)
      ((elig 3).mpr (by decide)) ((elig 4).mpr (by decide)) ((elig 5).mpr (by decide))
      (by decide) (by decide) (by decide)
  · obtain ⟨r,q⟩ := three_bits_for_three 8 demo 3 4 5
    refine ⟨r,?_⟩
    intro i j ai aj h
    obtain ⟨hne,ei,ej⟩ := (completion_iff (by decide) refl ps).mp h
    have u := (elig i).mp ei
    have v := (elig j).mp ej
    exact q i j (by unfold Among; omega) (by unfold Among; omega) hne
end MirrorResidue


/-!
Two Broken Mirrors · The actual Ember record, checked by Lean.
Original data © 2026 Onur Eşer, CC BY 4.0
https://github.com/Hephaestus-Zero/schur-545/blob/main/anc/S6-545.txt
https://creativecommons.org/licenses/by/4.0/
Hearthline Wick reordered by 373 modulo 546 and recolored 64 sites.
Each three-bit field at position i stores the pile of i. Position zero is unused.
All closed computations in the proofs below use kernel reduction.
-/

namespace Mirrors
open MirrorResidue
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

abbrev Good (c : Nat → Nat) : Prop := SumFree 182 c

def Six (c : Nat → Nat) : Prop := ∀ i, 0 < i → i ≤ 545 → c i < 6

def Break (c : Nat → Nat) (i : Nat) : Prop :=
  0 < i ∧ i ≤ 272 ∧ c i ≠ c (546-i)

def AtMostOne (c : Nat → Nat) : Prop :=
  ∀ i j, Break c i → Break c j → i = j

def AtMostTwo (c : Nat → Nat) : Prop :=
  ∀ i j k, Break c i → Break c j → Break c k → i = j ∨ i = k ∨ j = k




def packed : Nat := 0xb142292123a5d2ea64052991886d750add2c1ad502c2cd02a352a2c8e0721840a51868663929753a0368ba2572b00d2a90d572b11c900551a850598c54aa21d2e8013298164ae560b49d2e97406ab48066d600a5542470b06c3480ac32311c8c0a9d44045980085940155aa0391c0e432a00d3290cc720551a007696024ea00566b35a4c8763b2515a2d002b3582aa543859142a5540491c0ec75306a3480ec760aca6c0ad566c8e1629851a01864623928a952a814b328153a4335ba1576981c86c4016ab359ae40922850c8
def entry (i : Nat) : Nat := (packed >>> (3*i)) &&& 7
def SameLow (c : Nat → Nat) : Prop := ∀ i, 0 < i → i ≤ 273 → c i = entry i
def pile : Nat → Nat
  | 0 => 0xa080030101020c0c04103010006040c080830282041c1804003030704081808303070606080c08107060e0010081c1020a06080818103000406041018182040406000828
  | 1 => 0x208048410400900a08001454410020029000010500880800209000404024a08000450510000829201010004820008088050400004a0020041151400082804801041090082
  | 2 => 0x170010800200200130000200020400042000a400d0024000c004c00280004000488008900010000a00190018001200580128002100010200020000640020020008400740
  | 3 => 0x1001248020864404000480009091909004920002402412049248908800900012420202021240004800884092490241201200024900484c484800090001011308200924004
  | 4 => 0x60004c8000010001a68082c0002400045c000800000320000000003410165800088000d340416000000000260000008001d1000120001a080b2c000400000990003000
  | 5 => 0x40092020349092124a0008202480921212004901212004901242030900242000900000480021200486021240494024240490024242480920208002924248496020248010
  | _ => 0
def locked : Nat := 0x3b6bffef9bdfffdbff7f6ded6dfdff67fdeb7fedffbdbdfe5ffdeb6ffd6dfba5ffdedbdffd2efdb5fff6bfffd7fdefeffdbff6bdff77fffdb5bfb7f7fedfffdeefbffeb6e

/-- For each x verify its pile membership, and disjointness with that
same pile shifted by x. All possible positive y are checked at once. -/
def localTest (i : Nat) : Bool :=
  (entry i < 6) && (pile (entry i)).testBit i &&
  (((pile (entry i) >>> i) &&& pile (entry i)) == 0)

theorem localChecks : ∀ i, 0 < i → i ≤ 545 → localTest i = true := by
  have h : (List.range 545).all (fun t => localTest (t+1)) = true := by decide +kernel
  intro i hi hle
  obtain _ | t := i
  · omega
  exact List.all_eq_true.mp h t (List.mem_range.mpr (by omega))

theorem member {i : Nat} (hi : 0 < i) (hle : i ≤ 545) :
    entry i < 6 ∧ (pile (entry i)).testBit i = true ∧
      ((pile (entry i) >>> i) &&& pile (entry i)) = 0 := by
  have h := localChecks i hi hle
  simp only [localTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem six_entry : Six entry := fun _ hi hj => (member hi hj).1

theorem valid_entry : Good entry := by
  intro x y hx hy hz he eq
  have hzero := (member hx (by omega)).2.2
  have b := (member hy (by omega)).2.1
  have d := (member (i:=x+y) (by omega) (by omega)).2.1
  rw [← he] at b
  rw [← eq] at d
  have hb := congrArg (fun q : Nat => q.testBit y) hzero
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,d,b,Nat.zero_testBit] at hb
  contradiction

theorem exact_breaks (i : Nat) : Break entry i ↔ i = 182 ∨ i = 207 := by
  have h : (List.range 273).all (fun j =>
      (entry j != entry (546-j)) == (j == 182 || j == 207)) = true := by decide +kernel
  by_cases hi : i = 0
  · subst i
    simp [Break]
  by_cases hle : i ≤ 272
  · have hz := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at hz
    have hq := congrArg (fun b : Bool => b = true) hz
    simp [Bool.or_eq_true] at hq
    unfold Break
    exact ⟨fun t => hq.mp t.2.2,fun t => ⟨by omega,hle,hq.mpr t⟩⟩
  · unfold Break
    omega

theorem two_suffice : AtMostTwo entry := by
  intro i j k
  rw [exact_breaks, exact_breaks, exact_breaks]
  omega

theorem forced {c : Nat → Nat} (h : Good c) : Break c 182 :=
  ⟨by decide, by decide,h 182 182 (by decide) (by decide) (by decide) rfl⟩

theorem three_sites {c : Nat → Nat} (h : Good c)
    (h1 : c 25 = c 207) (h2 : c 25 = c 364) : Break c 207 := by
  refine ⟨by decide, by decide, ?_⟩
  intro h3
  exact h 25 339 (by decide) (by decide) (by decide) (h1.trans h3) h2

theorem two_forced_by_three {c : Nat → Nat} (h : Good c)
    (h1 : c 25 = c 207) (h2 : c 25 = c 364) : ¬ AtMostOne c := by
  intro ho
  have := ho _ _ (forced h) (three_sites h h1 h2)
  omega

end Mirrors


namespace Mirrors
open MirrorResidue

variable {c : Nat → Nat}

private theorem difference (h : Good c) {x y t a : Nat}
    (hx : 0 < x) (hy : 0 < y) (ht : x+y = t) (ht' : t ≤ 545)
    (p : c x = a) (q : c y = a) : c t ≠ a := by
  intro r
  exact h x y hx hy (by omega) (p.trans q.symm) (by rw [ht,p,r])

/-- The first 273 positions fix the color of 364 under a budget of two
breaks. The hard case is color 4. It forces both 83 and 99 to break. -/
theorem force364 (h : Good c) (hs : Six c) (l : SameLow c) (b : AtMostTwo c) :
    c 364 = 0 := by
  have v (i a : Nat) (p : 0 < i) (q : i ≤ 273) (r : entry i = a) : c i = a :=
    (l i p q).trans r
  have h1 : c 364 ≠ 1 := difference h (x:=96) (y:=268) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have h2 : c 364 ≠ 2 := difference h (x:=152) (y:=212) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have h3 : c 364 ≠ 3 := difference h (x:=95) (y:=269) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have h4 : c 364 ≠ 4 := by
    intro u
    have e83 := v 83 4 (by decide) (by decide) rfl
    have e99 := v 99 4 (by decide) (by decide) rfl
    have b83 : Break c 83 := ⟨by decide,by decide,
      h 99 364 (by decide) (by decide) (by decide) (e99.trans u.symm) ∘
      (fun a => e99.trans (e83.symm.trans a))⟩
    have b99 : Break c 99 := ⟨by decide,by decide,
      h 83 364 (by decide) (by decide) (by decide) (e83.trans u.symm) ∘
      (fun a => e83.trans (e99.symm.trans a))⟩
    have := b _ _ _ (forced h) b83 b99
    omega
  have h5 : c 364 ≠ 5 := difference h (x:=182) (y:=182) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have := hs 364 (by decide) (by decide)
  omega

theorem force207 (h : Good c) (hs : Six c) (l : SameLow c) (b : AtMostTwo c) :
    Break c 207 :=
  three_sites h ((l 25 (by decide) (by decide)).trans
    (l 207 (by decide) (by decide)).symm)
    ((l 25 (by decide) (by decide)).trans (force364 h hs l b).symm)

theorem force339 (h : Good c) (hs : Six c) (l : SameLow c) (b : AtMostTwo c) :
    c 339 = 3 := by
  have v (i a : Nat) (p : 0 < i) (q : i ≤ 273) (r : entry i = a) : c i = a :=
    (l i p q).trans r
  have h0 : c 339 ≠ 0 := fun e => (force207 h hs l b).2.2
    ((v 207 0 (by decide) (by decide) rfl).trans e.symm)
  have h1 : c 339 ≠ 1 := difference h (x:=92) (y:=247) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have h2 : c 339 ≠ 2 := difference h (x:=112) (y:=227) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have h4 : c 339 ≠ 4 := difference h (x:=91) (y:=248) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have h5 : c 339 ≠ 5 := difference h (x:=121) (y:=218) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have := hs 339 (by decide) (by decide)
  omega

theorem one_le_two (ho : AtMostOne c) : AtMostTwo c :=
  fun _ _ _ i j _ => Or.inl (ho _ _ i j)

/-- No side message of any size can make a one-break extension with this prefix. -/
theorem no_advice {Msg : Type} (choose : Msg → Nat → Nat) (msg : Msg)
    (h : Good (choose msg)) (hs : Six (choose msg)) (l : SameLow (choose msg)) :
    ¬ AtMostOne (choose msg) := by
  intro ho
  have := ho _ _ (forced h) (force207 h hs l (one_le_two ho))
  omega

/-- A decoder using just the prefix. It does not consult the hidden half. -/
def decode (low : Nat → Nat) (i : Nat) :=
  if i ≤ 273 then low i else if i = 364 then 0 else if i = 339 then 3 else low (546-i)

theorem recover (h : Good c) (hs : Six c) (l : SameLow c) (b : AtMostTwo c)
    (i : Nat) (hi : 0 < i) (hu : i ≤ 545) : c i = decode c i := by
  unfold decode
  split
  · rfl
  split
  · subst i
    exact force364 h hs l b
  split
  · subst i
    exact force339 h hs l b
  apply Classical.byContradiction
  intro eq
  have bad : Break c (546-i) :=
    ⟨by omega, by omega, by rw [show 546-(546-i)=i by omega]; exact Ne.symm eq⟩
  have := b _ _ _ (forced h) (force207 h hs l b) bad
  omega

theorem unique_completion (h : Good c) (hs : Six c) (l : SameLow c) (b : AtMostTwo c)
    (i : Nat) (hi : 0 < i) (hu : i ≤ 545) : c i = entry i := by
  rw [recover h hs l b i hi hu, recover valid_entry six_entry (fun _ _ _ => rfl) two_suffice i hi hu]
  unfold decode
  split
  · exact l _ hi (by omega)
  split
  · rfl
  split
  · rfl
  exact l _ (by omega) (by omega)

theorem fixed_prefix_minimum :
    (∃ d, Good d ∧ Six d ∧ SameLow d ∧ AtMostTwo d) ∧
    ¬ ∃ d, Good d ∧ Six d ∧ SameLow d ∧ AtMostOne d := by
  refine ⟨⟨entry, valid_entry, six_entry, fun _ _ _ => rfl, two_suffice⟩, ?_⟩
  rintro ⟨d,hd,sd,ld,od⟩
  exact no_advice (fun _ : Unit => d) () hd sd ld od

end Mirrors


namespace Mirrors
open MirrorResidue

/-- On valid full words the one-break budget means reflection everywhere
except at the compulsory pair. The center is its own reflection. -/
theorem one_break_iff_reflects {c : Nat → Nat} (h : Good c) :
    AtMostOne c ↔ Reflects 182 c := by
  constructor
  · intro ho x hx
    unfold Ordinary at hx
    change c x = c (546-x)
    by_cases hlow : x ≤ 272
    · apply Classical.byContradiction; intro he
      have := ho _ _ ⟨hx.1,hlow,he⟩ (forced h)
      omega
    by_cases hcenter : x = 273
    · subst x
      rfl
    apply Classical.byContradiction; intro he
    have bad : Break c (546-x) :=
      ⟨by omega, by omega, by rw [show 546-(546-x) = x by omega]; exact Ne.symm he⟩
    have := ho _ _ bad (forced h)
    omega
  · intro hr
    have only (i : Nat) (hi : Break c i) : i = 182 := by
      unfold Break at hi
      apply Classical.byContradiction; intro he
      exact hi.2.2 (hr i (by unfold Ordinary; omega))
    exact fun i j hi hj => (only i hi).trans (only j hj).symm

/-- The global one-break problem, without fixing any prefix or palette.
The words on the right ignore the entries at 182 and 364. -/
theorem global_reduction :
    (∃ c, Good c ∧ Six c ∧ AtMostOne c) ↔
    ∃ p : Nat → Nat, Reflects 182 p ∧ PartialOK 182 p ∧
      (∀ i, Ordinary 182 i → p i < 6) ∧
      ∃ a b, a < 6 ∧ b < 6 ∧ a ≠ b ∧ Eligible 182 p a ∧ Eligible 182 p b := by
  constructor
  · rintro ⟨c,h,s,o⟩
    have hr := (one_break_iff_reflects h).mp o
    have hp : PartialOK 182 c := by
      intro x y hx hy hz
      exact h x y hx.1 hy.1 hz.2.1
    have eq : fill 182 c (c 182) (c 364) = c := by
      funext x
      unfold fill
      split
      · subst x; rfl
      split
      · subst x; rfl
      rfl
    refine ⟨c,hr,hp,fun i hi => s i hi.1 (by unfold Ordinary at hi; omega),
      c 182,c 364,s _ (by decide) (by decide),s _ (by decide) (by decide),?_⟩
    exact (completion_iff (by decide) hr hp).mp (by rw [eq]; exact h)
  · rintro ⟨p,hr,hp,hs,a,b,ha,hb,hne,ea,eb⟩
    have h : Good (fill 182 p a b) :=
      (completion_iff (by decide) hr hp).mpr ⟨hne,ea,eb⟩
    refine ⟨_,h,?_,(one_break_iff_reflects h).mpr ?_⟩
    · intro i hi hu
      unfold fill
      split
      · exact ha
      split
      · exact hb
      exact hs i (by unfold Ordinary; omega)
    · intro i hi
      rw [fill_ordinary hi,fill_ordinary (ordinary_reflect hi)]
      exact hr i hi


/-- Reflect the low half of the record across 273. Neither exceptional
position is consulted when checking the ordinary positions. -/
def projected (i : Nat) := entry (min i (546-i))

theorem projected_reflects : Reflects 182 projected := by
  intro i hi
  unfold Ordinary at hi
  unfold projected
  congr 1
  omega

theorem projected_six (i : Nat) (hi : Ordinary 182 i) : projected i < 6 := by
  unfold projected
  unfold Ordinary at hi
  exact six_entry _ (by omega) (by omega)

/-- Move 339 from pile 3 to pile 0 and clear 182 and 364.
As in the full certificate, all mask memberships are checked below. -/
private def mask (k : Nat) : Nat :=
  match k with
  | 0 => pile 0 ^^^ (1 <<< 339) ^^^ (1 <<< 364)
  | 3 => pile 3 ^^^ (1 <<< 339)
  | 5 => pile 5 ^^^ (1 <<< 182)
  | _ => pile k

private def maskTest (i : Nat) : Bool :=
  i == 182 || i == 364 ||
   ((mask (projected i)).testBit i &&
    (((mask (projected i) >>> i) &&& mask (projected i)) == 0))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem maskMember {i : Nat} (hi : Ordinary 182 i) :
    (mask (projected i)).testBit i = true ∧
    ((mask (projected i) >>> i) &&& mask (projected i)) = 0 := by
  have h : (List.range 545).all (fun t => maskTest (t+1)) = true := by decide +kernel
  have hq := List.all_eq_true.mp h (i-1) (List.mem_range.mpr (by unfold Ordinary at hi; omega))
  have hn : i ≠ 364 := hi.2.2.2
  rw [Nat.sub_add_cancel hi.1] at hq
  simpa [maskTest, hi.2.2.1, hn] using hq

theorem projected_partial : PartialOK 182 projected := by
  intro x y hx hy hz he eq
  have hzero := (maskMember hx).2
  have b := (maskMember hy).1
  have d := (maskMember hz).1
  rw [← he] at b
  rw [← eq] at d
  have hb := congrArg (fun q : Nat => q.testBit y) hzero
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,d,b,Nat.zero_testBit] at hb
  contradiction

/-- Exactly one of the six colors can fill a hole without offending the
ordinary positions. The holes must take distinct colors. -/
theorem projected_eligible_iff {a : Nat} (ha : a < 6) :
    Eligible 182 projected a ↔ a = 5 := by
  constructor
  · intro e
    have block (x y j : Nat) (hx : Ordinary 182 x) (hy : Ordinary 182 y)
        (hd : x+182=y ∨ x+2*182=y) (p : projected x = j) (q : projected y = j) :
        a ≠ j := by
      intro hj
      exact e x y hx hy hd (p.trans hj.symm) (q.trans hj.symm)
    have h0 := block 25 207 0 (by unfold Ordinary; omega) (by unfold Ordinary; omega)
      (by decide) rfl rfl
    have h1 := block 59 241 1 (by unfold Ordinary; omega) (by unfold Ordinary; omega)
      (by decide) rfl rfl
    have h2 := block 152 334 2 (by unfold Ordinary; omega) (by unfold Ordinary; omega)
      (by decide) rfl rfl
    have h3 := block 33 215 3 (by unfold Ordinary; omega) (by unfold Ordinary; omega)
      (by decide) rfl rfl
    have h4 := block 91 455 4 (by unfold Ordinary; omega) (by unfold Ordinary; omega)
      (by decide) rfl rfl
    omega
  · rintro rfl x y hx hy hd he he'
    have b := (maskMember hx).1
    have d := (maskMember hy).1
    rw [he] at b
    rw [he'] at d
    have z : ((mask 5 >>> (y-x)) &&& mask 5) = 0 := by
      rcases hd with h|h
      · rw [show y-x=182 by omega]; decide +kernel
      · rw [show y-x=364 by omega]; decide +kernel
    have hb := congrArg (fun q : Nat => q.testBit x) z
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,show y-x+x=y by omega,
      d,b,Nat.zero_testBit] at hb
    contradiction

theorem projected_no_pair {a b : Nat} (ha : a < 6) (hb : b < 6) :
    ¬ Good (fill 182 projected a b) := by
  intro h
  obtain ⟨hne, ea, eb⟩ :=
    (completion_iff (by decide) projected_reflects projected_partial).mp h
  exact hne (((projected_eligible_iff ha).mp ea).trans ((projected_eligible_iff hb).mp eb).symm)

end Mirrors


#print axioms Mirrors.fixed_prefix_minimum
#print axioms Mirrors.unique_completion
#print axioms Mirrors.global_reduction
#print axioms Mirrors.projected_eligible_iff
#print axioms MirrorResidue.orientation_recovery_iff
#print axioms MirrorResidue.two_implies_one
#print axioms MirrorResidue.example23

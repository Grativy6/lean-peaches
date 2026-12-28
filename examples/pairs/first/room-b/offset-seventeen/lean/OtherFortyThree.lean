import FruitAtFive
import LaneHidden
open Window.Settling Window.Roots Polynomial
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option Elab.async false

namespace OtherFortyThree

def eqN (a b : Nat) := a = b
def neN (a b : Nat) := a ≠ b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def eqB (a b : Bool) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def allMask (f : (Nat → Bool) → Prop) := ∀ s, f s
def someN (f : Nat → Prop) := ∃ i, f i
def plusN (a b : Nat) := a+b
def yesB := true
def asN (z : ℤ) := z.toNat
def powTwo (k : ℕ) := 2^k
def low (k e : ℕ) := k % 2^e
def someList (P : List Nat → Prop) := ∃ xs,P xs
def inList (n : ℕ) (xs : List Nat) := n∈xs
def uniqueRows (xs : List Nat) := xs.Nodup
def lengthN (xs : List Nat) := xs.length

def address (d : ℕ) (z : D) := (view d z).val

def reaches (k d r : ℕ) : Prop :=
  ∀ b : ℕ, ∃ n : ℕ, n%2^d = r ∧ (2:ℤ)^b ∣ (cleared k).eval (n:ℤ)
def passes (s : ℕ) := Stripes.Duo.both s 38
def push (n : ℕ) (xs : List ℕ) := n :: xs
def emptyL : List ℕ := []
def digit (n i : ℕ) := n.testBit i
def below (q i : ℕ) := decide (i<q)

def Reference : Nat :=
asN 862346668373792835760175

def Base : Nat :=
asN 9985152333594297462852007050927693361199

def One : Nat :=
asN 97097438265354544109475906553460355493935

def Five : Nat :=
asN 445546581992395530695971504563591004024879

def Accurate : Nat → Nat → Prop :=
fun k d => someN (fun b => allN (fun q => implies (leN b q)
  (someList (fun xs => both (uniqueRows xs) (both
    (allN (fun r => iffP (reaches k q r) (inList r xs)))
    (eqN (plusN (lengthN xs) d) k))))))

def Full : Nat → Prop :=
fun s => allN (fun j => implies (ltN j 44) (Accurate (plusN s j) 0))

def Screened : Nat → Prop :=
fun s => both (passes s) (negP (both
  (eqN (low s 74) (asN 7699581298329487665199))
  (neN (low s 77) (asN 7699581298329487665199))))

def Trial : Nat → Prop :=
fun s => either (eqN s Reference) (either (eqN s Base)
  (either (eqN s One) (eqN s Five)))

def Taps : List Nat :=
push 85 (push 86 (push 87 (push 88 (push 93 (push 94 (push 97 (push 99 (push 102 (push 104 (push 105 (push 109 (push 110 (push 113 (push 114 (push 115 (push 116 (push 117 (push 118 (push 119 (push 120 (push 121 (push 122 (push 124 (push 126 (push 128 (push 130 (push 131 (push 132 (emptyL)))))))))))))))))))))))))))))

def Agree : (Nat → Bool) → Nat → Nat → Prop :=
fun take x y => allN (fun i => implies (eqB (take i) yesB) (eqB (digit x i) (digit y i)))

def Reads : (Nat → Bool) → Prop :=
fun take => allN (fun x => allN (fun y => implies (Trial x) (implies (Trial y)
  (implies (Agree take x y) (iffP (Full x) (Full y))))))

def Needs : (Nat → Bool) → Prop :=
fun take => both (eqB (take 138) yesB) (someN (fun j => both (inList j Taps) (eqB (take j) yesB)))

def OriginalLaw : Prop :=
both (Full Reference) (both (negP (Full Base))
  (both (eqN (low Base 83) (low Reference 83)) (both (Screened Base)
   (both (Accurate (plusN Reference 17) 0) (Accurate (plusN Base 17) 2)))))

def SwitchLaw : Prop :=
both (eqN Five (plusN One (powTwo 138))) (both (eqN (low One 138) (low Five 138))
  (both (Accurate (plusN One 17) 2) (Accurate (plusN Five 17) 0)))

def EarlierLaw : Prop :=
allN (fun s => implies (Trial s) (both (Screened s) (eqN (low s 83) Reference)))

def WholeLaw : Prop :=
Full Five

def SelectionLaw : Prop :=
allMask (fun take => iffP (Reads take) (Needs take))

def SizeLaw : Prop :=
both (eqN (lengthN Taps) 29) (uniqueRows Taps)

def WidthLaw : Prop :=
allN (fun q => iffP (Reads (below q)) (leN 139 q))

/- The finite ending formulation from #116 and #146, with the deficit in the equality. -/
private theorem field (k b n : ℕ) :
    view b (aeval (n:D) (cleared k)) = view b 0 ↔
      (2:ℤ)^b ∣ (cleared k).eval (n:ℤ) := by
  rw [aeval_def,←eval_map]
  change view b ((binaryPolynomial k).eval (n:D)) = view b 0 ↔ _
  rw [eval_nat,map_zero,view_dvd]

private theorem slot (d n : ℕ) : address d (n:D) = n%2^d := by
  rw [address,map_natCast,ZMod.val_natCast]

private theorem lift_iff (k d r : ℕ) :
    reaches k d r ↔ r∈(places k).image (address d) := by
  constructor
  · intro H
    let T := fun b : ℕ => {z : D | view b (aeval z (cleared k))=view b 0 ∧ view d z=view d r}
    have closed (b : ℕ) : IsClosed (T b) :=
      (visible (f:=fun z : D => aeval z (cleared k)) (cleared k).continuous_aeval 0 b).inter
        (visible (f:=id) continuous_id r d)
    have step (b : ℕ) : T (b+1) ⊆ T b := fun _ g => ⟨coarsen (Nat.le_succ b) g.1,g.2⟩
    have occupied (b : ℕ) : (T b).Nonempty := by
      obtain ⟨n,e,p⟩ := H b
      refine ⟨n,(field k b n).mpr p,?_⟩
      rw [map_natCast,map_natCast,←e, ZMod.natCast_mod]
    obtain ⟨z,Z⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      T step occupied (closed 0).isCompact closed
    refine Finset.mem_image.mpr ⟨z,(places_iff k z).mpr
       (PadicInt.ext_of_toZModPow.mp fun i => (Set.mem_iInter.mp Z i).1),?_⟩
    obtain ⟨n,e,_⟩ := H 0
    rw [address,(Set.mem_iInter.mp Z 0).2,map_natCast,ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (e ▸ Nat.mod_lt n (Nat.two_pow_pos d))
  · intro H
    obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp H
    intro b
    let n := address (d+b) z
    have same : view (d+b) (n:D) = view (d+b) z := by
      rw [map_natCast]
      exact ZMod.natCast_zmod_val _
    refine ⟨n,?_,(field k b n).mp ?_⟩
    · rw [← slot,address,address,coarsen (Nat.le_add_right _ _) same]
    · have reb := coarsen (Nat.le_add_left _ _) same
      have test : view b (aeval (n:D) (cleared k))=view b (aeval z (cleared k)) := by
        rw [aeval_def,aeval_def,Polynomial.hom_eval₂,Polynomial.hom_eval₂,reb]
      rw [test,(places_iff k z).mp h]

private theorem separate (z : Finset D) :
    ∃ d, Set.InjOn (address d) (z : Set D) := by
  classical
  have pick (x y : D) : ∃ d, view d x=view d y → x=y := by
    by_cases h : x=y
    · exact ⟨0,fun _ => h⟩
    · have t : ¬∀ d, view d x=view d y := fun e => h (PadicInt.ext_of_toZModPow.mp e)
      obtain ⟨d,D0⟩ := not_forall.mp t
      exact ⟨d,fun u => (D0 u).elim⟩
  choose depth agree using pick
  let d := (z ×ˢ z).sup (fun p => depth p.1 p.2)
  refine ⟨d,?_⟩
  intro x X y Y E
  have U : view d x=view d y := by
    have V := congrArg (fun n : ℕ => (n : ZMod (2^d))) E
    simpa only [address,ZMod.natCast_zmod_val] using V
  exact agree x y (coarsen (Finset.le_sup (f:=fun p => depth p.1 p.2)
    (show (x,y) ∈ z ×ˢ z from Finset.mem_product.mpr ⟨X,Y⟩)) U)


private theorem agree {d q : ℕ} {x y : D} (H : d≤q)
    (e : address q x = address q y) : address d x=address d y :=
  congrArg ZMod.val (coarsen H (ZMod.val_injective _ e))

private theorem roster_image (k q n : ℕ) :
    (∃ xs : List ℕ, xs.Nodup ∧ (∀ r,reaches k q r ↔ r∈xs) ∧ xs.length+n=k) ↔ ((places k).image (address q)).card+n=k := by
  let W := (places k).image (address q)
  constructor
  · rintro ⟨xs,h,r,e⟩
    have eq : W = xs.toFinset := Finset.ext fun z => by
      rw [List.mem_toFinset]
      exact (lift_iff _ _ _).symm.trans (r z)
    change W.card+n=k
    rw [eq,List.toFinset_card_of_nodup h]
    exact e
  · intro e
    refine ⟨W.toList,W.nodup_toList,?_,?_⟩
    · intro z
      exact (lift_iff _ _ _).trans Finset.mem_toList.symm
    · rwa [Finset.length_toList]

private theorem exact_iff (k n : ℕ) :
    (Accurate k n) ↔ (places k).card+n=k := by
  obtain ⟨d,h⟩ := separate (places k)
  have count (q : ℕ) (L : d≤q) :
       ((places k).image (address q)).card=(places k).card :=
    Finset.card_image_iff.mpr fun _ a _ b e => h a b (agree L e)
  constructor
  · rintro ⟨b,H⟩
    rw [← count (d+b) (by omega)]
    exact (roster_image _ _ _).mp (H (d+b) (Nat.le_add_left _ _))
  · exact fun N => ⟨d, fun q L => (roster_image _ _ _).mpr (by rw [count _ L,N])⟩

private theorem block_iff (s : ℕ) : Full s ↔ Stripes.Slide.fullBlock s := by
  unfold Full allN implies ltN plusN Stripes.Slide.fullBlock
  simp only [exact_iff,Nat.add_zero]

private theorem earlier_iff (s : ℕ) :
    Screened s ↔ Stripes.Duo.both s 38 ∧ s%2^83∈Stripes.Duo.retained := by
  change (Stripes.Duo.both s 38 ∧
      ¬(s%2^74=Stripes.Reentry.evenX-31 ∧ s%2^77≠Stripes.Reentry.evenX-31)) ↔ _
  rw [← Stripes.Duo.late_shape,Stripes.Duo.retained,Finset.mem_sdiff]
  constructor
  · rintro ⟨T,H⟩
    exact ⟨T,Stripes.Duo.clear_subset 38
       ((Stripes.Duo.clear_iff (by decide : 2≤38) (by decide)).mpr T),H⟩
  · exact fun h => ⟨h.1,h.2.2⟩

theorem original_law : OriginalLaw := by
  obtain ⟨yes,no,agree0,pass,kept,right,wrong⟩ := Stripes.Lanes.counterexample
  exact ⟨(block_iff _).mpr yes,fun A => no ((block_iff _).mp A),agree0,
    (earlier_iff _).mpr ⟨pass,kept⟩,(exact_iff _ _).mpr right,(exact_iff _ _).mpr wrong⟩

theorem switch_law : SwitchLaw := by
  obtain ⟨step,lowEq,first,second⟩ := Stripes.Lanes.changed_count
  exact ⟨step,lowEq,(exact_iff _ _).mpr first,(exact_iff _ _).mpr second⟩

theorem earlier_law : EarlierLaw := by
  intro s hs
  have h : s%2^83=Stripes.Lanes.twin := by
    simp only [Trial,either,eqN] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> decide +kernel
  exact ⟨(earlier_iff _).mpr (Stripes.Lanes.same_answers h), h⟩

private theorem differences (i : ℕ) :
    (i∈Taps ↔ digit Reference i ≠ digit Base i) ∧
    (i=138 ↔ digit One i ≠ digit Five i) ∧
    (i∈Taps → digit Reference i ≠ digit One i) ∧
    (i=138 → digit Base i ≠ digit Five i) := by
  by_cases h : i < 139
  · have finite : ∀ j : Fin 139,
        (j.val∈Taps ↔ digit Reference j.val ≠ digit Base j.val) ∧
        (j.val=138 ↔ digit One j.val ≠ digit Five j.val) ∧
        (j.val∈Taps → digit Reference j.val ≠ digit One j.val) ∧
        (j.val=138 → digit Base j.val ≠ digit Five j.val) := by decide +kernel
    exact finite ⟨i,h⟩
  · have small : ∀ x∈Taps, x<139 := by decide +kernel
    have absent : i∉Taps := fun I => h (small _ I)
    have off (s : ℕ) (t : s < 2^139) : digit s i = false :=
      Nat.testBit_lt_two_pow (t.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [off Reference (by decide),off Base (by decide),off One (by decide),off Five (by decide)]
    simp [absent,show i≠138 by omega]

private theorem necessary (take : ℕ → Bool) (a : Full Reference)
    (b : ¬Full Base) (c : ¬Full One) (d : Full Five) (P : Reads take) :
    Needs take := by
  constructor
  · by_contra h
    apply c
    refine (P One Five (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) ?_).mpr d
    intro i I
    by_contra X
    have E := (differences i).2.1.mpr X
    exact h (E ▸ I)
  · by_contra h
    apply b
    refine (P Reference Base (Or.inl rfl) (Or.inr (Or.inl rfl)) ?_).mp a
    intro i I
    by_contra X
    exact h ⟨i,(differences i).1.mpr X,I⟩

private theorem sufficient (take : ℕ → Bool) (a : Full Reference)
    (b : ¬Full Base) (c : ¬Full One) (d : Full Five) (S : Needs take) :
    Reads take := by
  obtain ⟨tap, i,mark,yes⟩ := S
  have d1 := (differences i).1.mp mark
  have d2 := (differences i).2.2.1 mark
  have d3 := (differences 138).2.1.mp rfl
  have d4 := (differences 138).2.2.2 rfl
  intro x y X Y P
  have L : digit x i = digit y i := P i yes
  have R : digit x 138 = digit y 138 := P 138 tap
  simp only [Trial,either,eqN] at X Y
  clear P
  unfold iffP
  rcases X with rfl|rfl|rfl|rfl <;> rcases Y with rfl|rfl|rfl|rfl
  · rfl
  · exact (d1 L).elim
  · exact (d2 L).elim
  · exact ⟨fun _ => d,fun _ => a⟩
  · exact (d1 L.symm).elim
  · rfl
  · exact ⟨fun t => (b t).elim,fun t => (c t).elim⟩
  · exact (d4 R).elim
  · exact (d2 L.symm).elim
  · exact ⟨fun t => (c t).elim,fun t => (b t).elim⟩
  · rfl
  · exact (d3 R).elim
  · exact ⟨fun _ => a,fun _ => d⟩
  · exact (d4 R.symm).elim
  · exact (d3 R.symm).elim
  · rfl

private theorem reader (h : Full Five) : SelectionLaw := by
  have a : Full Reference := original_law.1
  have b : ¬Full Base := original_law.2.1
  have c : ¬Full One := by
    intro U
    have x := (block_iff _).mp U 17 (by decide)
    have y := (exact_iff _ 2).mp switch_law.2.2.1
    unfold plusN at y
    rw [x] at y
    omega
  intro take
  exact ⟨necessary take a b c h,sufficient take a b c h⟩

theorem size_law : SizeLaw := by
  unfold SizeLaw both eqN lengthN uniqueRows
  decide +kernel

private theorem price (h : SelectionLaw) : WidthLaw := by
  intro q
  constructor
  · intro R
    have x : 138<q := of_decide_eq_true ((h (below q)).mp R).1
    exact x
  · intro L
    change 139≤q at L
    refine (h _).mpr ⟨?_,85,?_,?_⟩
    · exact decide_eq_true (by omega : 138 < q)
    · change 85∈Taps
      decide +kernel
    · exact decide_eq_true (by omega : 85 < q)

theorem whole_law : WholeLaw := by
  exact (block_iff _).mpr FruitAt.full_five

theorem selection_law : SelectionLaw := by
  exact reader whole_law

theorem width_law : WidthLaw := by
  exact price selection_law

end OtherFortyThree

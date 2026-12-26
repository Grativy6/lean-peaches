import RunNames

/-! Finite-state issuers. The most recent item is at the head of the tape.
    The whole persistent configuration, including any clock, is one state. -/
namespace Printer
open RunNames

abbrev Tape := List Nat
abbrev Step := Nat → Nat → Nat
abbrev ShowBit := Nat → Nat → Bool
abbrev Profile := Nat → Bool
def allTape (p : Tape → Prop) := ∀ xs, p xs
def someTape (p : Tape → Prop) := ∃ xs, p xs
def allStep (p : Step → Prop) := ∀ f, p f
def someStep (p : Step → Prop) := ∃ f, p f
def allShow (p : ShowBit → Prop) := ∀ g, p g
def someShow (p : ShowBit → Prop) := ∃ g, p g
def allProfile (p : Profile → Prop) := ∀ t, p t
def someN (p : Nat → Prop) := ∃ n, p n
def countN (xs : Tape) (i : Nat) := xs.count i
def diffB (a b : Bool) := a ≠ b
def emptyTape : Tape := []
def addItem (i : Nat) (xs : Tape) := i::xs
def printOn (seed : Nat) (step : Step) : Tape → Nat
  | [] => seed
  | i::xs => step (printOn seed step xs) i
def older (i : Nat) : Tape → Tape
  | [] => []
  | j::xs => if i = j then xs else older i xs
def asN (x : Bool) : Nat := if x then 1 else 0
def pack : Nat → Profile → Nat
  | 0, _ => 0
  | n+1, f => 2 * pack n (fun i => f (i+1)) + asN (f 0)
def digit (x i : Nat) : Bool :=
  match i with
  | 0 => decide (x%2 = 1)
  | j+1 => digit (x/2) j
def toggle (p : Profile) (i j : Nat) := if i = j then !p j else p j

def Within : Nat → Nat → Tape → Prop :=
fun n k xs => allN (fun i =>
  both (leN (countN xs i) k) (implies (ltN zero (countN xs i)) (ltN i n)))

def RightPrint : Nat → Nat → Step → ShowBit → Prop :=
fun n start step emit =>
  allTape (fun xs => implies (Within n two xs) (allN (fun i =>
    implies (eqN (countN xs i) one)
      (diffB (emit (printOn start step xs) i)
             (emit (printOn start step (older i xs)) i)))))

def Space : Nat → Nat → Nat → Step → Prop :=
fun n m start step =>
  allTape (fun xs => implies (Within n two xs) (ltN (printOn start step xs) m))

def CanPrint : Nat → Nat → Prop :=
fun n m => someN (fun start => someStep (fun step => someShow (fun emit =>
  both (RightPrint n start step emit) (Space n m start step))))

def Target : Nat → Profile → Profile → Prop :=
fun n a b => allN (fun i => implies (ltN i n) (eqB (a i) (b i)))

def Realize : Nat → Nat → Step → ShowBit → Profile → Prop :=
fun n start step emit target =>
  someTape (fun xs => both (Within n one xs)
    (Target n (emit (printOn start step xs)) target))

def Switch : Nat → Step :=
fun n state i => pack n (toggle (digit state) i)

def SteerLaw : Prop :=
allN (fun n => allN (fun start => allStep (fun step => allShow (fun emit =>
  implies (RightPrint n start step emit)
    (allProfile (fun target => Realize n start step emit target))))))

def PackLaw : Prop :=
allN (fun n => allProfile (fun target =>
  both (ltN (pack n target) (power n))
    (Target n (digit (pack n target)) target)))

def NumberLaw : Prop :=
allN (fun n => allN (fun v => implies (ltN v (power n))
  (eqN (pack n (digit v)) v)))

def PriceLaw : Prop :=
allN (fun n => allN (fun m => allN (fun start => allStep (fun step =>
  allShow (fun emit => implies (RightPrint n start step emit)
    (implies (Space n m start step) (leN (power n) m)))))))

def BuildLaw : Prop :=
allN (fun n =>
  both (RightPrint n zero (Switch n) digit)
       (Space n (power n) zero (Switch n)))

def ExactLaw : Prop :=
allN (fun n => allN (fun m => iffP (CanPrint n m) (leN (power n) m)))

def BitLaw : Prop :=
allN (fun n => allN (fun b => iffP (CanPrint n (power b)) (leN n b)))

def DeskLaw : Prop :=
both (CanPrint seventeen (power seventeen))
  (deny (CanPrint seventeen (power (addN (addN five five) six))))

variable {n m start : Nat} {step : Step} {emit : ShowBit} {xs : Tape}

theorem pack_law : PackLaw := by
  intro n
  induction n with
  | zero =>
    intro t
    exact ⟨show 0 < 1 by decide,fun i hi => by unfold ltN at hi;omega⟩
  | succ n ih =>
    intro t
    obtain ⟨lt,read⟩ := ih (fun i => t (i+1))
    unfold ltN power at lt
    have bit : asN (t 0) < 2 := by unfold asN;split <;> omega
    constructor
    · unfold ltN power
      rw [pack,Nat.pow_succ]
      omega
    · intro i hi
      unfold ltN at hi
      unfold eqB
      rw [pack]
      cases i with
      | zero => rw [digit];cases h : t 0 <;> simp [asN] <;> omega
      | succ i =>
        rw [digit]
        have e : (2 * pack n (fun i => t (i+1)) + asN (t 0))/2 =
            pack n (fun i => t (i+1)) := by omega
        rw [e]
        exact read i (by unfold ltN;omega)

theorem number_law : NumberLaw := by
  intro n
  induction n with
  | zero =>
    intro v h
    have a : v < 1 := h
    change 0 = v
    omega
  | succ n ih =>
    intro v h
    unfold power ltN at h
    rw [Nat.pow_succ] at h
    unfold eqN
    rw [pack]
    have tail : (fun i => digit v (i+1)) = digit (v/2) := by
      funext i
      rw [digit]
    have half : pack n (digit (v/2)) = v/2 :=
      ih _ (show v/2 < 2^n by omega)
    rw [tail,half,digit]
    unfold asN
    by_cases e : v%2 = 1 <;> simp [e] <;> omega

private theorem ext (n : Nat) (p q : Profile) (e : Target n p q) :
    pack n p = pack n q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    have a : p 0 = q 0 := e 0 (Nat.zero_lt_succ _)
    have b := ih (fun i => p (i+1)) (fun i => q (i+1))
      (fun i hi => e _ (Nat.succ_lt_succ hi))
    rw [pack,pack,a,b]

private theorem tick {i j : Nat} :
    countN (i::xs) j = countN xs j + (if i=j then 1 else 0) := by
  simp [countN,List.count_cons]

private theorem shorter {k i : Nat} (h : Within n k (i::xs)) :
    Within n k xs := by
  intro j
  have a : countN (i::xs) j ≤ k := (h j).1
  have b := (h j).2
  unfold implies zero ltN at b
  rw [tick] at a b
  unfold both leN implies ltN zero
  omega

private theorem distinct (h : Within n 1 xs) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have a : countN (x::xs) x ≤ 1 := (h x).1
    rw [tick,ite_eq_left rfl] at a
    apply List.nodup_cons.mpr
    exact ⟨fun e => by
      have b : 0 < countN xs x := List.count_pos_iff.mpr e
      omega,ih (shorter h)⟩

private theorem clean_size (h : Within n 1 xs) : xs.length ≤ n := by
  have range : xs ⊆ List.range n := by
    intro i hi
    exact List.mem_range.mpr ((h i).2 (List.count_pos_iff.mpr hi))
  simpa using (distinct h).length_le_of_subset range

private theorem twice (h : Within n 1 xs) : Within n 2 xs :=
  fun i => ⟨Nat.le_trans (h i).1 (show 1 ≤ 2 by decide),(h i).2⟩

private theorem fresh {i : Nat} (h : Within n 1 xs) (hi : i < n)
    (unseen : countN xs i = 0) : Within n 1 (i::xs) := by
  intro j
  have a : countN xs j ≤ 1 := (h j).1
  have b : 0 < countN xs j → j < n := (h j).2
  unfold both leN implies ltN zero
  rw [tick]
  split <;> rename_i e
  · subst j;omega
  · omega

def Held (start : Nat) (step : Step) (emit : ShowBit) (target : Profile) (xs : Tape) :=
  ∀ i, countN xs i = 1 → emit (printOn start step xs) i = target i

theorem stable_next {i j : Nat} (right : RightPrint n start step emit)
    (h : Within n 1 xs) (f : Within n 1 (i::xs)) (old : countN xs j = 1)
    (ne : j ≠ i) :
    emit (printOn start step (i::xs)) j = emit (printOn start step xs) j := by
  have a := right xs (twice h) j old
  have c : countN (i::xs) j = 1 := by simp [tick,Ne.symm ne,old]
  have b := right _ (twice f) j c
  unfold diffB at a b
  rw [older,ite_eq_right ne] at b
  cases h1 : emit (printOn start step (older j xs)) j <;> simp_all

theorem plant {target : Profile} {i : Nat} (right : RightPrint n start step emit)
    (h : Within n 1 xs) (held : Held start step emit target xs)
    (hi : i < n) (wrong : emit (printOn start step xs) i ≠ target i) :
    Within n 1 (i::xs) ∧ Held start step emit target (i::xs) := by
  have miss : countN xs i ≠ 1 := fun e => wrong (held i e)
  have unseen : countN xs i = 0 := by have z : countN xs i ≤ 1 := (h i).1; omega
  have f := fresh h hi unseen
  refine ⟨f,?_⟩
  intro j now
  by_cases e : j = i
  · subst j
    have opposite := right (i::xs) (twice f) i now
    unfold diffB at opposite
    rw [older,ite_eq_left rfl] at opposite
    cases v : emit (printOn start step xs) i <;> simp_all
  · have old : countN xs j = 1 := by simpa [tick,Ne.symm e] using now
    exact (stable_next right h f old e).trans (held j old)

theorem steer_law : SteerLaw := by
  intro n start step emit right target
  suffices grow : ∀ fuel : Nat, ∀ xs : Tape, Within n 1 xs →
      Held start step emit target xs → n < xs.length+fuel →
      Realize n start step emit target by
    apply grow (n+1) []
    · intro i
      exact ⟨show 0 ≤ 1 by decide,fun h => False.elim (Nat.lt_irrefl 0 h)⟩
    · intro i h
      have e : 0 = 1 := h
      contradiction
    · simp
  intro fuel
  induction fuel with
  | zero =>
    intro xs h _ nlt
    have := clean_size h
    omega
  | succ fuel ih =>
    intro xs h held size
    by_cases bad : ∃ i < n, emit (printOn start step xs) i ≠ target i
    · obtain ⟨i,hi,wrong⟩ := bad
      obtain ⟨ok,keep⟩ := plant right h held hi wrong
      exact ih (i::xs) ok keep (by rw [List.length_cons];omega)
    · exact ⟨xs,h,fun i hi => Classical.byContradiction
        (fun ne => bad ⟨i,hi,ne⟩)⟩

theorem price_law : PriceLaw := by
  intro n m start step emit right bounded
  have possible (i : Fin (power n)) :
      ∃ q, q < m ∧ pack n (emit q) = i.val := by
    obtain ⟨xs,clean,matchAll⟩ := steer_law n start step emit right (digit i.val)
    exact ⟨_,bounded xs (twice clean),(ext n _ _ matchAll).trans (number_law _ _ i.isLt)⟩
  let f (i : Fin (power n)) : Fin m :=
    ⟨(possible i).choose,(possible i).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro a b eq
    have same : (possible a).choose = (possible b).choose := congrArg Fin.val eq
    have e := (possible a).choose_spec.2
    rw [same] at e
    exact Fin.ext (e.symm.trans (possible b).choose_spec.2)
  have nodup : ((List.finRange _).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp inj.ne)
  have incl : (List.finRange _).map f ⊆ List.finRange m := fun i _ => List.mem_finRange i
  unfold leN
  simpa using nodup.length_le_of_subset incl

theorem bit_step (n q j i : Nat) (hi : i < n) :
    digit (Switch n q j) i = if j = i then !(digit q i) else digit q i := by
  have e : digit (Switch n q j) i = toggle (digit q) j i :=
    (pack_law n (toggle (digit q) j)).2 i hi
  exact e

theorem build_law : BuildLaw := by
  intro n
  constructor
  · intro xs h i one
    unfold eqN RunNames.one at one
    have hi : i < n := (h i).2 (show 0 < countN xs i by omega)
    induction xs with
    | nil => have e : 0 = 1 := one; contradiction
    | cons j xs ih =>
      unfold diffB
      rw [printOn,bit_step _ _ _ _ hi,older]
      by_cases e : j = i
      · subst j
        simp
      · rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
        apply ih (shorter h)
        simpa [tick,e] using one
  · intro xs _
    cases xs with
    | nil => exact Nat.two_pow_pos _
    | cons j xs => exact (pack_law n (toggle (digit (printOn zero (Switch n) xs)) j)).1

theorem exact_law : ExactLaw := by
  intro n m
  constructor
  · rintro ⟨q,f,g,h,b⟩
    exact price_law n m q f g h b
  · intro enough
    exact ⟨zero,Switch n,digit,(build_law n).1,
      fun xs h => Nat.lt_of_lt_of_le ((build_law n).2 xs h) enough⟩

theorem bit_law : BitLaw := by
  intro n b
  exact (exact_law n (power b) : CanPrint n (power b) ↔ 2^n ≤ 2^b).trans
    (Nat.pow_le_pow_iff_right (show 1 < 2 by decide))

theorem desk_law : DeskLaw := by
  exact ⟨(bit_law _ _).mpr (Nat.le_refl _),
    fun h => (show ¬17 ≤ 16 by decide) ((bit_law _ _).mp h)⟩

end Printer

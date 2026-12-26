import Printer

/-! An issuer must stop excessive uses, not assume them away.
Each cell goes from 0 through cap inclusive. The next accepted visit
increments it. A refusal leaves the state intact. -/
namespace Quota
open RunNames Printer

def someNote (p : (Tape → Nat) → Prop) := ∃ f, p f
def someReader (p : (Nat → Nat → Nat → Bool) → Prop) := ∃ f, p f
def under (i cap : Nat) := decide (i < cap)
def sixteen : Nat := 16
def twentySix : Nat := 26
def twentySeven : Nat := 27
def capacity (cap n : Nat) := (cap+1)^n
def atCell (cap state i : Nat) : Nat :=
  match i with
  | 0 => state % (cap+1)
  | j+1 => atCell cap (state / (cap+1)) j
def compact (cap n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k+1 => f 0 + (cap+1) * compact cap k (fun i => f (i+1))
def probe (fuel : Nat) (move : Step) (permit : ShowBit) (q i : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | k+1 => if permit q i then 1 + probe k move permit (move q i) i else 0

def Ready : Nat → Nat → Nat → Step → ShowBit → Prop :=
fun n cap start move permit =>
  allTape (fun xs => implies (Within n cap xs)
    (allN (fun i => implies (ltN i n)
      (iffP (eqB (permit (printOn start move xs) i) lit)
        (ltN (countN xs i) cap)))))

def Cells : Nat → Nat → Nat → Nat → Step → Prop :=
fun n cap m start move =>
  allTape (fun xs => implies (Within n cap xs) (ltN (printOn start move xs) m))

def Supports : Nat → Nat → Nat → Prop :=
fun n cap m =>
  someN (fun start => someStep (fun move => someShow (fun permit =>
    both (Ready n cap start move permit) (Cells n cap m start move))))

def Allow : Nat → ShowBit :=
fun cap state i => under (atCell cap state i) cap

def Advance : Nat → Nat → Step :=
fun n cap state i =>
  choose (Allow cap state i)
    (compact cap n (fun j =>
      choose (sameN j i) (successor (atCell cap state j)) (atCell cap state j)))
    state

def UsedBit : ShowBit :=
fun state i => sameN (atCell two state i) one

def OldBits : Nat → Tape → Nat :=
fun n xs => pack n (fun i => sameN (countN xs i) one)

def AddOn : Nat → Nat → Prop :=
fun n m =>
  someNote (fun note => someReader (fun check =>
    allTape (fun xs => implies (Within n two xs)
      (both (ltN (note xs) m)
        (allN (fun i => implies (ltN i n)
          (iffP (eqB (check (OldBits n xs) (note xs) i) lit)
            (ltN (countN xs i) two))))))))

def RadixLaw : Prop :=
allN (fun n => allN (fun cap => allN (fun state =>
  implies (ltN state (capacity cap n))
    (eqN (compact cap n (atCell cap state)) state))))

def ProbeLaw : Prop :=
allN (fun n => allN (fun cap => allN (fun start => allStep (fun move =>
  allShow (fun permit => implies (Ready n cap start move permit)
    (allTape (fun xs => implies (Within n cap xs)
      (allN (fun i => implies (ltN i n)
        (eqN (addN (countN xs i) (probe cap move permit (printOn start move xs) i))
          cap))))))))))

def PriceLaw : Prop :=
allN (fun n => allN (fun cap => allN (fun m =>
  implies (Supports n cap m) (leN (capacity cap n) m))))

def BuildLaw : Prop :=
allN (fun n => allN (fun cap =>
  both (Ready n cap zero (Advance n cap) (Allow cap))
       (Cells n cap (capacity cap n) zero (Advance n cap))))

def CorrectLaw : Prop :=
allN (fun n => allN (fun cap => allTape (fun xs =>
  implies (Within n cap xs) (allN (fun i => implies (ltN i n)
    (eqN (atCell cap (printOn zero (Advance n cap) xs) i) (countN xs i)))))))

def HoldLaw : Prop :=
allN (fun n => allN (fun cap => allN (fun state => allN (fun i =>
  implies (eqB (Allow cap state i) off) (eqN (Advance n cap state i) state)))))

def ExactLaw : Prop :=
allN (fun n => allN (fun cap => allN (fun m =>
  iffP (Supports n cap m) (leN (capacity cap n) m))))

def TicketLaw : Prop :=
allN (fun n => RightPrint n zero (Advance n two) UsedBit)

def RetrofitLaw : Prop :=
allN (fun n => allN (fun m => iffP (AddOn n m) (leN (power n) m)))

def DeskLaw : Prop :=
both (Supports seventeen two (power twentySeven))
  (both (deny (Supports seventeen two (power twentySix)))
    (both (AddOn seventeen (power seventeen))
          (deny (AddOn seventeen (power sixteen)))))

variable {n cap m start : Nat} {move : Step} {permit : ShowBit}
variable {f : Nat → Nat} {xs : Tape}

private theorem encode {n : Nat} (bound : ∀ i < n, f i ≤ cap) :
    compact cap n f < capacity cap n ∧
    ∀ i < n, atCell cap (compact cap n f) i = f i := by
  induction n generalizing f with
  | zero =>
    exact ⟨show 0 < 1 by decide, fun _ hi => by omega⟩
  | succ n ih =>
    have x := bound 0 (by omega)
    obtain ⟨p,read⟩ := ih (f:=fun i => f (i+1)) (fun i hi => bound _ (by omega))
    have pos := Nat.zero_lt_succ cap
    constructor
    · have h := Nat.mul_le_mul_left (cap+1) p
      rw [Nat.mul_succ] at h
      rw [compact]
      unfold capacity at *
      rw [Nat.pow_succ,Nat.mul_comm ((cap+1)^n)]
      omega
    · intro i hi
      rw [compact]
      cases i with
      | zero => rw [atCell,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
      | succ i =>
        rw [atCell,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega),Nat.zero_add]
        exact read i (by omega)

theorem radix_law : RadixLaw := by
  intro n
  induction n with
  | zero =>
    intro k q h
    change q < 1 at h
    change 0 = q
    omega
  | succ n ih =>
    intro k q bound
    change q < (k+1)^(n+1) at bound
    rw [Nat.pow_succ, Nat.mul_comm] at bound
    have low : q/(k+1) < (k+1)^n := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      rw [Nat.mul_comm]
      exact bound
    have h : compact k n (atCell k (q/(k+1))) = q/(k+1) := ih _ _ low
    have e : (fun i => atCell k q (i+1)) = atCell k (q/(k+1)) := by
      funext i; rw [atCell]
    unfold eqN
    rw [compact,e,h,atCell]
    exact Nat.mod_add_div q (k+1)

private theorem tick {i j : Nat} :
    countN (i::xs) j = countN xs j + (if i=j then 1 else 0) := by
  simp [countN,List.count_cons]

private theorem append_ok {i : Nat} (h : Within n cap xs) (hi : i < n)
    (can : countN xs i < cap) : Within n cap (i::xs) := by
  intro j
  have a : countN xs j ≤ cap := (h j).1
  have b : 0 < countN xs j → j < n := (h j).2
  unfold both leN implies ltN zero
  rw [tick]
  split <;> rename_i e
  · subst j; omega
  · omega

private theorem prefix_ok {i : Nat} (h : Within n cap (i::xs)) : Within n cap xs := by
  intro j
  have a : countN (i::xs) j ≤ cap := (h j).1
  have b : 0 < countN (i::xs) j → j < n := (h j).2
  rw [tick] at a b
  unfold both leN implies ltN zero
  omega

private theorem count_by_probing (ok : Ready n cap start move permit)
    (i : Nat) (hi : i < n) (fuel : Nat)
    (h : Within n cap xs) (enough : cap ≤ countN xs i + fuel) :
    countN xs i + probe fuel move permit (printOn start move xs) i = cap := by
  induction fuel generalizing xs with
  | zero =>
    rw [probe]
    have a : countN xs i ≤ cap := (h i).1
    omega
  | succ k ih =>
    have test : permit (printOn start move xs) i = true ↔ countN xs i < cap :=
      ok xs h i hi
    rw [probe]
    split <;> rename_i answer
    · have go := append_ok h hi (test.mp answer)
      have b : countN (i::xs) i = countN xs i+1 := by simp [tick]
      have next := ih go (by omega)
      rw [b,printOn] at next
      omega
    · have a : countN xs i ≤ cap := (h i).1
      have := mt test.mpr answer
      omega

theorem probe_law : ProbeLaw := by
  intro n cap start move permit ok xs h i hi
  exact count_by_probing ok i hi cap h (by omega)

/-- A word for any prescribed count vector. -/
private def spell (f : Nat → Nat) : Nat → Tape
  | 0 => []
  | n+1 => List.replicate (f n) n ++ spell f n

private theorem spelled (f : Nat → Nat) (n j : Nat) :
    countN (spell f n) j = if j < n then f j else 0 := by
  induction n with
  | zero => simp [spell,countN]
  | succ n ih =>
    unfold countN at *
    simp only [spell,List.count_append,List.count_replicate,beq_iff_eq,ih]
    by_cases e : n = j
    · subst j;simp
    · split <;> split <;> split <;> omega

private theorem word_exists (bound : ∀ i < n, f i ≤ cap) :
    ∃ xs, Within n cap xs ∧ ∀ j < n, countN xs j = f j := by
  refine ⟨spell f n,?_,?_⟩
  · intro j
    unfold both leN implies ltN zero
    rw [spelled]
    split <;> rename_i e
    · exact ⟨bound j e,fun _ => e⟩
    · omega
  · intro j hj
    rw [spelled,ite_eq_left hj]

private theorem each_digit (k q i : Nat) : atCell k q i ≤ k := by
  induction i generalizing q with
  | zero => rw [atCell]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  | succ i ih => rw [atCell];exact ih _

private theorem enough_states {r : Nat} (code : Nat → Nat)
    (seen : ∀ j < r, ∃ q, q < m ∧ code q = j) : r ≤ m := by
  have sub : List.range r ⊆ (List.range m).map code := by
    intro j hj
    obtain ⟨q,hq,eq⟩ := seen j (List.mem_range.mp hj)
    exact List.mem_map.mpr ⟨q,List.mem_range.mpr hq,eq⟩
  simpa using List.nodup_range.length_le_of_subset sub

private theorem compact_ext (n k : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i = g i) :
    compact k n f = compact k n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have a := ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => h _ (by omega))
    rw [compact,compact,a,h 0 (by omega)]

theorem price_law : PriceLaw := by
  rintro n cap m ⟨start,move,permit,ok,size⟩
  apply enough_states (fun q => compact cap n (fun i => cap - probe cap move permit q i))
  intro j hj
  obtain ⟨xs,h,w⟩ := word_exists (n:=n) (cap:=cap) (f:=atCell cap j)
    (fun i _ => each_digit _ _ _)
  refine ⟨printOn start move xs,size xs h,?_⟩
  apply Eq.trans _ (show compact cap n (atCell cap j) = j from radix_law n cap j hj)
  apply compact_ext
  intro i hi
  have p : countN xs i + probe cap move permit (printOn start move xs) i = cap :=
    probe_law n cap start move permit ok xs h i hi
  have t := w i hi
  omega

theorem hold_law : HoldLaw := by
  intro n cap q i no
  change Allow cap q i = false at no
  simp [Advance,choose,no,eqN]

private theorem update {q i : Nat} (_hi : i < n) (can : atCell cap q i < cap) :
    Advance n cap q i = compact cap n (fun j =>
      atCell cap q j + if i = j then 1 else 0) := by
  have yes : Allow cap q i = true := decide_eq_true can
  unfold Advance choose
  rw [ite_eq_left yes]
  apply compact_ext
  intro j _
  by_cases eq : i = j
  · subst j; simp [sameN,successor]
  · simp [sameN,Ne.symm eq,eq]

private theorem correct (h : Within n cap xs) :
    printOn zero (Advance n cap) xs = compact cap n (countN xs) := by
  induction xs with
  | nil =>
    have e (a : Nat) : compact cap a (countN []) = 0 := by
      have zeroes (b : Nat) : compact cap b (fun _ => 0) = 0 := by
        induction b with
        | zero => rfl
        | succ b ih => rw [compact,ih];simp
      exact (compact_ext a cap _ (fun _ => 0) (by intros;rfl)).trans (zeroes _)
    exact (e n).symm
  | cons i xs ih =>
    have pre := prefix_ok h
    have nxt : countN (i::xs) i = countN xs i+1 := by simp [tick]
    have hi : i < n := (h i).2 (show 0 < countN (i::xs) i by omega)
    have earlier : ∀ j < n, countN xs j ≤ cap := fun j _ => (pre j).1
    have fit : countN (i::xs) i ≤ cap := (h i).1
    have ok : atCell cap (compact cap n (countN xs)) i < cap := by
      rw [(encode earlier).2 _ hi]
      omega
    rw [printOn,ih pre,update hi ok]
    apply compact_ext
    intro j hj
    rw [tick,(encode earlier).2 _ hj]

theorem correct_law : CorrectLaw := by
  intro n cap xs h i hi
  change atCell cap (printOn zero (Advance n cap) xs) i = countN xs i
  rw [correct h]
  exact (encode (cap:=cap) (f:=countN xs) (n:=n) (fun j _ => (h j).1)).2 _ hi

theorem build_law : BuildLaw := by
  intro n cap
  constructor
  · intro xs h i hi
    have a := correct_law n cap xs h i hi
    unfold eqN at a
    unfold iffP eqB Allow under ltN lit
    rw [a,decide_eq_true_eq]
  · intro xs h
    unfold ltN
    rw [correct h]
    exact (encode (f:=countN xs) (fun j _ => (h j).1)).1

theorem exact_law : ExactLaw := by
  intro n cap m
  refine ⟨price_law n cap m,?_⟩
  intro le
  obtain ⟨a,b⟩ := build_law n cap
  exact ⟨zero,Advance n cap,Allow cap,a,fun xs h => Nat.lt_of_lt_of_le (b xs h) le⟩

private theorem earlier_count {i : Nat} (h : Within n two xs)
    (once : countN xs i = 1) :
    Within n two (older i xs) ∧ countN (older i xs) i = 0 := by
  induction xs with
  | nil => have e : 0 = 1 := once; contradiction
  | cons j xs ih =>
    rw [older]
    rw [tick] at once
    by_cases e : i = j
    · subst j
      simp only [↓reduceIte] at once ⊢
      exact ⟨prefix_ok h,by omega⟩
    · rw [ite_eq_right e]
      rw [ite_eq_right (Ne.symm e)] at once
      exact ih (prefix_ok h) once

theorem ticket_law : TicketLaw := by
  intro n xs h i once
  have hi := (h i).2 (show 0 < countN xs i by change countN xs i = 1 at once;omega)
  obtain ⟨e,c⟩ := earlier_count h once
  have x := correct_law n two xs h i hi
  have y := correct_law n two (older i xs) e i hi
  unfold eqN at once x y
  unfold diffB UsedBit sameN
  rw [x,y,c,once]
  decide

private theorem profiles (n : Nat) (a b : Profile) (h : ∀ i < n, a i = b i) :
    pack n a = pack n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i => a (i+1)) (fun i => b (i+1)) (fun i hi => h _ (by omega))
    rw [pack,pack,h 0 (by omega),e]

theorem retrofit_law : RetrofitLaw := by
  intro n m
  constructor
  · rintro ⟨note,check,rule⟩
    let allOff := pack n (fun _ => false)
    apply enough_states (fun c => pack n (fun i => !(check allOff c i)))
    intro j hj
    let wanted (i : Nat) := if digit j i then 2 else 0
    have bound : ∀ i < n, wanted i ≤ 2 := by intro i _; unfold wanted; split <;> omega
    obtain ⟨xs,h,c⟩ := word_exists bound
    obtain ⟨cost,test⟩ := rule xs h
    have unseen : OldBits n xs = allOff := by
      apply profiles
      intro i hi
      simp only [sameN,one,c i hi,wanted]
      cases digit j i <;> rfl
    refine ⟨note xs,cost,?_⟩
    apply Eq.trans _ (show pack n (digit j) = j from number_law _ _ hj)
    apply profiles
    intro i hi
    have e : check (OldBits n xs) (note xs) i = true ↔ countN xs i < 2 := test i hi
    rw [unseen,c i hi] at e
    unfold wanted at e
    cases u : digit j i <;> cases t : check allOff (note xs) i <;> simp_all
  · intro le
    let spent (xs : Tape) (i : Nat) := decide (countN xs i = 2)
    refine ⟨fun xs => pack n (spent xs),fun _ q i => !digit q i,?_⟩
    intro xs h
    constructor
    · exact Nat.lt_of_lt_of_le (pack_law n (spent xs)).1 le
    · intro i hi
      change (!digit (pack n (spent xs)) i) = true ↔ countN xs i < 2
      have e : digit (pack n (spent xs)) i = spent xs i := (pack_law n _).2 _ hi
      have bound : countN xs i ≤ 2 := (h i).1
      rw [e]
      unfold spent
      by_cases c : countN xs i = 2 <;> simp [c] <;> omega

theorem desk_law : DeskLaw := by
  exact ⟨(exact_law _ _ _).mpr (show 3^17 ≤ 2^27 by decide),
    fun h => (show ¬3^17 ≤ 2^26 by decide) ((exact_law _ _ _).mp h),
    (retrofit_law _ _).mpr (Nat.le_refl _),
    fun h => (show ¬2^17 ≤ 2^16 by decide) ((retrofit_law _ _).mp h)⟩

end Quota

import Lean

/-!
Two people keep the same cap N and weighted total p+2d. Can the receiver
tell whether this integer rule accepts the original report?

The motivating inputs are upper bounds on pressure excess and turn shortfall
in a model of a swirl. This standalone example proves what survives a handoff
for the displayed integer rule. Its conclusions concern the test.
-/

namespace Peaches.Seventeen

def bill (p d : Nat) := p + 2*d
def free (p d : Nat) := 995499 - 150*bill p d - d
def price (p d : Nat) := 21747000 * bill p d
def fits (n p d : Nat) := decide (bill p d ≤ 400 ∧ (n+1)*price p d ≤ free p d ^ 2)
def covers (p d : Nat) (cap : Option Nat) :=
  match cap with
  | none => decide (bill p d = 0)
  | some n => fits n p d

theorem zero_works (n : Nat) {p d : Nat} (h : bill p d = 0) : fits n p d = true := by
  simp [fits,price,h]

theorem all_caps (p d : Nat) :
    covers p d none = true ↔ ∀ n, fits n p d = true := by
  simp only [covers,decide_eq_true_eq]
  refine ⟨fun h n => zero_works n h,fun h => ?_⟩
  by_cases w : bill p d = 0
  · exact w
  have one : 1 ≤ price p d := by unfold price; omega
  have b := h (free p d ^ 2)
  rw [fits,decide_eq_true_eq] at b
  have low := Nat.mul_le_mul_left (free p d ^ 2 + 1) one
  omega

theorem cap_range {p d : Nat} (low : 0 < bill p d) (limit : bill p d ≤ 400) (n : Nat) :
    fits n p d = true ↔ n < free p d ^ 2 / price p d := by
  have pos : 0 < price p d := by unfold price;omega
  rw [fits,decide_eq_true_eq,and_iff_right limit,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le pos]

/-- For positive total within 400, eligible component caps are strictly below this. -/
def boundary (b d : Nat) := (995499 - 150*b - d)^2 / (21747000*b)

theorem down {i j : Nat} (b : Nat) (h : i ≤ j) : boundary b j ≤ boundary b i :=
  Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.sub_le_sub_left h _) 2)

def splits : List Nat := (List.range 401).filter
  (fun b => boundary b 0 != boundary b (b/2))

/-- (weighted total, first turn allowance changing the first rejected cap). -/
def cuts : List (Nat × Nat) := [
    (11,5), (44,2), (58,15), (121,9), (133,58), (137,60),
    (159,67), (163,16), (179,71), (225,89), (247,51), (284,65),
    (297,34), (307,79), (320,21), (355,7), (385,134)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem exact_splits :
    splits = cuts.map Prod.fst := by decide +kernel

theorem count : splits.length = 17 := by rw [exact_splits]; decide

def valid (row : Nat × Nat) : Bool :=
  let b := row.1
  let c := row.2
  decide (0 < c ∧ 2*c ≤ b ∧ b ≤ 400 ∧
    boundary b (c-1) = boundary b 0 ∧
    boundary b c + 1 = boundary b 0 ∧
    boundary b c = boundary b (b/2) ∧ 1 < boundary b c)

theorem valid_rows : cuts.all valid = true := by decide +kernel

theorem switch {b c : Nat} (h : (b,c) ∈ cuts) :
    0 < c ∧ 2*c ≤ b ∧ b ≤ 400 ∧
    boundary b (c-1) = boundary b 0 ∧
    boundary b c + 1 = boundary b 0 ∧
    boundary b c = boundary b (b/2) ∧ 1 < boundary b c := by
  have good := List.all_eq_true.mp valid_rows (b,c) h
  exact of_decide_eq_true good

theorem split_iff (b : Nat) (hb : b ≤ 400) :
    boundary b 0 ≠ boundary b (b/2) ↔ ∃ c, (b,c) ∈ cuts := by
  have a : b ∈ splits ↔ boundary b 0 ≠ boundary b (b/2) := by
    simp [splits,show b < 401 by omega]
  rw [← a,exact_splits,List.mem_map]
  constructor
  · rintro ⟨⟨r,c⟩,h,e⟩
    change r=b at e
    exact ⟨c,e ▸ h⟩
  · rintro ⟨c,h⟩
    exact ⟨(b,c),h,rfl⟩

def carry (b d : Nat) : Bool := cuts.any (fun row => row.1 == b && decide (row.2 ≤ d))

theorem carry_iff (b d : Nat) :
    carry b d = true ↔ ∃ c, (b,c) ∈ cuts ∧ c ≤ d := by
  simp only [carry,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r,c⟩,h,e,l⟩
    change r=b at e
    subst r
    exact ⟨c,h,l⟩
  · rintro ⟨c,h,l⟩
    exact ⟨(b,c),h,rfl,l⟩

theorem compress {b d : Nat} (hb : b≤400) (hd : 2*d≤b) :
    boundary b d + (carry b d).toNat = boundary b 0 := by
  have top := down b (Nat.zero_le d)
  have low := down b (show d≤b/2 by omega)
  cases h : carry b d with
  | true =>
    obtain ⟨c,hc,cd⟩ := (carry_iff b d).mp h
    obtain ⟨_,_,_,_,cut,last,_⟩ := switch hc
    have m := down b cd
    rw [Bool.toNat_true]
    omega
  | false =>
    rw [Bool.toNat_false,Nat.add_zero]
    by_cases eq : boundary b 0 = boundary b (b/2)
    · omega
    obtain ⟨c,hc⟩ := (split_iff b hb).mp eq
    have nc : d < c := by
      by_cases bad : c ≤ d
      · have he := (carry_iff b d).mpr ⟨c,hc,bad⟩
        simp [h] at he
      · omega
    have bound := down b (show d ≤ c-1 by omega)
    have k := (switch hc).2.2.2.1
    omega

def exceptional (n b : Nat) := decide (n+1 = boundary b 0) && splits.contains b

def extra (n p d : Nat) := exceptional n (bill p d) && carry (bill p d) d

def read (n b : Nat) (bit : Bool) : Bool :=
  decide (b = 0 ∨ b ≤ 400 ∧ n+bit.toNat < boundary b 0)

theorem read_exact (n p d : Nat) :
    read n (bill p d) (extra n p d) = fits n p d := by
  by_cases zero : bill p d = 0
  · rw [zero_works n zero];simp [read,zero]
  by_cases hi : bill p d ≤ 400
  · have h := compress hi (show 2*d≤bill p d by unfold bill;omega)
    have key := cap_range (Nat.pos_of_ne_zero zero) hi n
    change fits n p d = true ↔ n < boundary (bill p d) d at key
    rw [Bool.eq_iff_iff,read,decide_eq_true_eq,key]
    have a : (carry (bill p d) d).toNat ≤ 1 := by cases carry (bill p d) d <;> decide
    by_cases s : n+1=boundary (bill p d) 0
    · have bit : extra n p d = carry (bill p d) d := by
        cases e : carry (bill p d) d with
        | false => simp [extra,e]
        | true =>
          obtain ⟨c,hc,_⟩ := (carry_iff _ _).mp e
          have m : bill p d ∈ splits := by
            rw [exact_splits,List.mem_map];exact ⟨(bill p d,c),hc,rfl⟩
          simp [extra,exceptional,s,m,e]
      rw [bit]
      omega
    have bit : extra n p d = false := by simp [extra,exceptional,s]
    rw [bit,Bool.toNat_false]
    omega
  simp [read,fits,hi,zero]

theorem no_addition {n p d : Nat} (plain : exceptional n (bill p d) = false) :
    read n (bill p d) false = fits n p d := by
  simpa only [extra,plain,Bool.false_and] using read_exact n p d

theorem witness {b c : Nat} (row : (b,c) ∈ cuts) :
    let n := boundary b 0 - 1
    bill (b-2*(c-1)) (c-1) = b ∧ bill (b-2*c) c = b ∧
    fits n (b-2*(c-1)) (c-1) = true ∧ fits n (b-2*c) c = false := by
  obtain ⟨start,enough,limit,left,right,_,pos⟩ := switch row
  have u : bill (b-2*(c-1)) (c-1) = b := by unfold bill;omega
  have v : bill (b-2*c) c = b := by unfold bill;omega
  refine ⟨u,v,?_,?_⟩
  · rw [cap_range (by omega) (by omega)]
    unfold free price
    rw [u]
    change boundary b 0 - 1 < boundary b (c-1)
    omega
  · rw [← Bool.not_eq_true,cap_range (by omega) (by omega)]
    unfold free price
    rw [v]
    change ¬boundary b 0 - 1 < boundary b c
    omega

theorem iff_needed (n b : Nat) :
    exceptional n b = true ↔
    ∃ p d p' d', bill p d = b ∧ bill p' d' = b ∧ fits n p d ≠ fits n p' d' := by
  constructor
  · intro yes
    simp only [exceptional,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at yes
    obtain ⟨eq,h⟩ := yes
    rw [exact_splits,List.mem_map] at h
    obtain ⟨⟨r,c⟩,row,e⟩ := h
    change r=b at e
    subst r
    obtain ⟨u,v,good,bad⟩ := witness row
    exact ⟨_,_,_,_,u,v,by rw [show n=boundary b 0-1 by omega,good,bad];decide⟩
  · rintro ⟨p,d,p',d',a,a',bad⟩
    cases e : exceptional n b with
    | true => rfl
    | false =>
      have h := no_addition (p:=p) (d:=d) (n:=n) (by rw [a,e])
      have k := no_addition (p:=p') (d:=d') (n:=n) (by rw [a',e])
      rw [a] at h
      rw [a'] at k
      exact (bad (h.symm.trans k)).elim

structure Report where
  n : Nat
  p : Nat
  d : Nat

def view (x : Report) := (x.n, bill x.p x.d)
def answer (x : Report) := fits x.n x.p x.d
def bit (x : Report) := extra x.n x.p x.d

theorem one_three_seven :
    view ⟨318,19,59⟩ = (318,137) ∧ view ⟨318,17,60⟩ = (318,137) ∧
    answer ⟨318,19,59⟩ = true ∧ answer ⟨318,17,60⟩ = false ∧
    bit ⟨318,19,59⟩ = false ∧ bit ⟨318,17,60⟩ = true := by decide +kernel

def transfer (old target b : Nat) :=
  ∀ p d p' d', bill p d = b → bill p' d' = b →
    extra old p d = extra old p' d' → fits target p d = fits target p' d'

theorem retarget (old target b : Nat) :
    transfer old target b ↔ old = target ∨ exceptional target b = false := by
  constructor
  · intro sent
    by_cases e : old = target
    · exact Or.inl e
    right
    by_cases yes : exceptional target b = true
    case neg => exact Bool.eq_false_iff.mpr yes
    have notold : exceptional old b = false := by
      have size := (Bool.and_eq_true _ _).mp yes
      have gap : old+1 ≠ boundary b 0 := by
        have eq := of_decide_eq_true size.1
        omega
      simp [exceptional,gap]
    obtain ⟨p,d,p',d',a,c,ne⟩ := (iff_needed target b).mp yes
    exact (ne (sent p d p' d' a c (by simp only [extra,a,c,notold,Bool.false_and]))).elim
  rintro (e|same) p d p' d' h k bits
  · rw [←e,←read_exact,←read_exact old p' d',bits,h,k]
  have x := no_addition (p:=p) (d:=d) (n:=target) (by rw [h,same])
  have y := no_addition (p:=p') (d:=d') (n:=target) (by rw [k,same])
  rw [←x,←y,h,k]

/-- Payment if a receiving participant can ask for any cap later. -/
def keep (p d : Nat) := carry (bill p d) d

theorem for_later (p d n : Nat) :
    read n (bill p d) (exceptional n (bill p d) && keep p d) = fits n p d :=
  read_exact n p d

theorem switch_back : ¬ transfer 317 318 137 ∧ transfer 318 317 137 ∧
    ¬ transfer 319 318 137 ∧ transfer 318 319 137 := by
  rw [retarget,retarget,retarget,retarget]
  decide +kernel

theorem same_packet :
    answer ⟨317,19,59⟩ = true ∧ answer ⟨317,17,60⟩ = true ∧
    view ⟨317,19,59⟩ = view ⟨317,17,60⟩ ∧
    bit ⟨317,19,59⟩ = bit ⟨317,17,60⟩ ∧
    keep 19 59 = false ∧ keep 17 60 = true := by decide +kernel

/-- The receiver can return an unambiguous answer or leave both outcomes open. -/
def receive (n b : Nat) : Option Bool :=
  if exceptional n b then none else some (read n b false)

theorem said {n p d : Nat} {v : Bool} (h : receive n (bill p d) = some v) :
    fits n p d = v := by
  cases hi : exceptional n (bill p d) with
  | true => simp [receive,hi] at h
  | false => simpa [receive,hi,no_addition hi] using h

theorem open_iff (n b : Nat) :
    receive n b = none ↔
    ∃ p d p' d', bill p d = b ∧ bill p' d' = b ∧ fits n p d ≠ fits n p' d' := by
  rw [← iff_needed]
  simp [receive]

/-- The cutoff in the printed table works for every compatible split. -/
theorem turn_cut {b c p d : Nat} (row : (b,c) ∈ cuts) (same : bill p d = b) :
    fits (boundary b 0 - 1) p d = true ↔ d < c := by
  obtain ⟨start,room,limit,left,right,last,_⟩ := switch row
  rw [cap_range (by omega) (by omega)]
  unfold free price
  rw [same]
  change boundary b 0 - 1 < boundary b d ↔ _
  by_cases h : d < c
  · have better := down b (show d ≤ c-1 by omega)
    omega
  have worse := down b (show c ≤ d by omega)
  omega

theorem no_reader : ¬ ∃ f : Nat × Nat → Bool, ∀ r : Report, f (view r) = answer r := by
  rintro ⟨f,h⟩
  obtain ⟨a,b,u,v,_⟩ := one_three_seven
  have x := h ⟨318,19,59⟩
  have y := h ⟨318,17,60⟩
  rw [a,u] at x
  rw [b,v] at y
  simp [x] at y

open Lean

/-- All 69 splits of 137 at each of three adjacent caps. -/
def rows137 : List Json := [317,318,319].flatMap fun n => (List.range 69).map fun d =>
  let p := 137 - 2*d
  Json.mkObj [
    ("id",toJson s!"n{n}.p{p}.d{d}"),("reading",toJson s!"{n}/137"),
    ("answers",Json.mkObj [
      ("rule",toJson (if fits n p d then "inside" else "open")),
      ("pair",toJson s!"{p}/{d}"),
      ("changedCap",toJson (if fits 318 p d then "inside" else "open"))
    ])]

def board137 : Json := Json.mkObj [
    ("questions", toJson ["rule","pair","changedCap"]),
    ("subjects",Json.mkObj [
      ("rule",toJson "Does the integer rule in RingLab.Allowance.guarantees certify the band?"),
      ("pair",toJson "What were p and d in the original report?"),
      ("changedCap",toJson "Would the same report pass if the cap were 318?")]),
    ("states", toJson rows137)]

def describe (n b : Nat) : String :=
  match receive n b with
  | some true => "Every split passes the test."
  | some false => "This test leaves every split open."
  | none =>
    match cuts.lookup b with
    | some d => s!"Both answers fit. Below {d} on the turn allowance the test passes. At {d} or above it stays open."
    | none => "The split matters here."

/-- A chapter generated from the receiver's information alone. Keep the
cap and total with the question even if an edited case has the same answer. -/
def chapter (n b : Nat) : Json :=
  let verdict := match receive n b with
    | some true => "all_pass"
    | some false => "all_open"
    | none => "split"
  let row := Json.mkObj [
    ("key", toJson "split.allowance"),
    ("question", toJson s!"Does the test pass at cap {n} and total {b}?"),
    ("given", toJson ("Nonnegative whole allowances for pressure p and turn d. The total b = p + 2d. " ++
      "Pass when b ≤ 400 and 21747000 × (N+1) × b ≤ (995499 − 150b − d)². " ++
      s!"The receiver has N = {n} and b = {b}. The split is unavailable.")),
    ("answer", toJson (describe n b)),
    ("limit", toJson ("The verdict describes an integer test. An open verdict gives no " ++
      "counterexample to the motivating physical claim. A changed cap may need another bit.")),
    ("source", toJson "examples/receipts/Seventeen.lean"),
    ("declaration", toJson "Peaches.Seventeen.open_iff"),
    ("also", toJson ["Peaches.Seventeen.said","Peaches.Seventeen.turn_cut","Peaches.Seventeen.retarget"]),
    ("tags", toJson ["receipt","split","allowance","cap","pressure","turn"]),
    ("input", Json.mkObj [("cap",toJson n),("total",toJson b)]),
    ("verdict", toJson verdict),
    ("turn_cut_if_split", toJson (if exceptional n b then cuts.lookup b else none))]
  Json.mkObj [("chapter",toJson "When is one bit worth keeping?"),
              ("origin",toJson "Lean PEACHES arithmetic example"), ("revision",toJson 1),
              ("entries",toJson [row])]

def natural (text : String) : IO Nat := do
  let some n := text.toNat? | throw (IO.userError "Expected a nonnegative whole number.")
  return n

end Peaches.Seventeen

open Peaches.Seventeen in
def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    for n in [317,318,319] do
      IO.println s!"Cap {n}, total 137. {describe n 137}"
  | ["--board"] => IO.println board137.compress
  | ["--cuts"] =>
    for (b,d) in cuts do
      IO.println s!"total {b}, cap {boundary b 0 - 1}, first open turn {d}"
  | ["--chapter",n,b] => IO.println (chapter (← natural n) (← natural b)).compress
  | [n,b] => IO.println (describe (← natural n) (← natural b))
  | _ => throw (IO.userError "Choose CAP TOTAL, --chapter CAP TOTAL, --board, --cuts or no arguments.")

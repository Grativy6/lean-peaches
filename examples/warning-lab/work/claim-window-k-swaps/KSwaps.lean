import Capacity

/- Fixed-width reports for one Boolean decision at each labeled run.
   The machine order is reversed for ranking, so each newest position
   splits the outcomes into two consecutive blocks. -/
namespace Window.K

-- Pascal's binomial coefficients and their inclusive partial sums.
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => choose n j + choose n (j+1)

def ways : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | n+1, k+1 => ways n (k+1) + ways n k

theorem zero_limit (n : Nat) : ways n 0 = 1 := by cases n <;> rfl

theorem increment (n k : Nat) :
    ways n (k+1) = ways n k + choose n (k+1) := by
  induction n generalizing k with
  | zero => simp [ways, choose]
  | succ n ih =>
    cases k with
    | zero =>
      rw [show ways (n+1) (0+1) = ways n (0+1) + ways n 0 from rfl, zero_limit (n+1),
          choose, ih 0, zero_limit, choose]
      omega
    | succ k =>
      rw [show ways (n+1) (k+1+1) = ways n (k+1+1) + ways n (k+1) from rfl,
        show ways (n+1) (k+1) = ways n (k+1)+ways n k from rfl, choose]
      have := ih k
      have := ih (k+1)
      omega

theorem binomial_sum (n k : Nat) :
    ways n k = ((List.range (k+1)).map (choose n)).sum := by
  induction k with
  | zero => simp [zero_limit, List.range_succ, choose]
  | succ k ih =>
    rw [increment, List.range_succ, List.map_append, List.sum_append, ih]
    simp

theorem positive (n k : Nat) : 0 < ways n k := by
  induction k with
  | zero => rw [zero_limit]; decide
  | succ k h => rw [increment]; omega

theorem saturated (n k : Nat) (h : n ≤ k) : ways n k = 2^n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [ways, ih (k+1) (by omega), ih k (by omega), Nat.pow_succ]
      omega

def weight : List Bool → Nat
  | [] => 0
  | b::xs => b.toNat + weight xs

theorem weight_bound (xs : List Bool) : weight xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons b xs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    rw [weight, List.length_cons]
    omega

def rank (k : Nat) : List Bool → Nat
  | [] => 0
  | false::xs => rank k xs
  | true::xs => ways xs.length k + rank (k-1) xs

def expand : Nat → Nat → Nat → List Bool
  | 0, _, _ => []
  | n+1, k, r =>
    if r < ways n k then false :: expand n k r
    else true :: expand n (k-1) (r - ways n k)

theorem round_trip (xs : List Bool) (k : Nat) (h : weight xs ≤ k) :
    rank k xs < ways xs.length k ∧ expand xs.length k (rank k xs) = xs := by
  induction xs generalizing k with
  | nil => exact ⟨by simp [rank,ways],rfl⟩
  | cons b xs ih =>
    cases b with
    | false =>
      have sub : weight xs ≤ k := by simpa [weight] using h
      obtain ⟨lt,back⟩ := ih k sub
      rw [List.length_cons,rank,expand,ite_eq_left lt,back]
      refine ⟨?_,rfl⟩
      cases k with
      | zero => simpa only [zero_limit] using lt
      | succ k => rw [ways]; omega
    | true =>
      cases k with
      | zero => simp [weight] at h
      | succ k =>
        have allow : weight xs ≤ k := by simp [weight] at h; omega
        obtain ⟨lt,back⟩ := ih k allow
        rw [List.length_cons, rank, Nat.succ_sub_one, expand, ite_eq_right (by omega),
            Nat.add_sub_cancel_left, Nat.succ_sub_one, back,
            show ways (xs.length+1) (k+1) = ways xs.length (k+1)+ways xs.length k from rfl]
        exact ⟨by omega,rfl⟩

theorem every_rank (n k r : Nat) (h : r < ways n k) :
    (expand n k r).length = n ∧ weight (expand n k r) ≤ k ∧ rank k (expand n k r) = r := by
  induction n generalizing k r with
  | zero =>
    rw [ways] at h
    simp [expand,weight,rank,show r = 0 by omega]
  | succ n ih =>
    rw [expand]
    split
    · rename_i low
      obtain ⟨len,wt,eq⟩ := ih k r low
      simp [len,weight,wt,rank,eq]
    · rename_i high
      cases k with
      | zero => rw [zero_limit] at h high; omega
      | succ k =>
        rw [ways] at h
        obtain ⟨len,wt,eq⟩ := ih k (r-ways n (k+1)) (by omega)
        simp only [Nat.succ_sub_one, List.length_cons, len, weight, rank, eq]
        simp
        omega

-- A receiver wants the exact bit string or a distinct overflow reply.
def answer (k : Nat) (xs : List Bool) : Option (List Bool) :=
  if weight xs ≤ k then some xs else none

def code (n k : Nat) (a : Option (List Bool)) : Nat :=
  match a with
  | some xs => rank k xs
  | none => ways n k

def readCode (n k r : Nat) : Option (List Bool) :=
  if r < ways n k then some (expand n k r) else none

def encode (k : Nat) (xs : List Bool) := code xs.length k (answer k xs)

theorem decode_encode (k : Nat) (xs : List Bool) :
    readCode xs.length k (encode k xs) = answer k xs ∧
    (encode k xs = ways xs.length k ↔ k < weight xs) := by
  by_cases ok : weight xs ≤ k
  · obtain ⟨lt,eq⟩ := round_trip xs k ok
    simp [encode,answer,ok,code,readCode,lt,eq,Nat.ne_of_lt lt,Nat.not_lt.mpr ok]
  · simp [encode,answer,ok,code,readCode,Nat.lt_of_not_ge ok]

-- Setting flag to false tests only promised inputs. True demands that all
-- violations receive a separate outcome. No extra symbol if none can occur.
def size (n k : Nat) (flag : Bool) :=
  if flag = true ∧ k < n then ways n k + 1 else ways n k

def Adequate (n k : Nat) (flag : Bool) (bits : Nat) : Prop :=
  ∃ send : List Bool → Fin (2^bits), ∃ read : Fin (2^bits) → Option (List Bool),
    ∀ xs : List Bool, xs.length = n → (flag = true ∨ weight xs ≤ k) →
      read (send xs) = answer k xs

private theorem all_yes (n : Nat) : weight (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,weight,ih,Nat.add_comm]

theorem realizable (n k : Nat) (flag : Bool) (i : Fin (size n k flag)) :
    ∃ xs : List Bool, xs.length = n ∧ (flag = true ∨ weight xs ≤ k) ∧
      code n k (answer k xs) = i.val := by
  by_cases lo : i.val < ways n k
  · obtain ⟨len,wt,eq⟩ := every_rank n k i.val lo
    exact ⟨expand n k i.val,len,Or.inr wt,by rw [answer, ite_eq_left wt]; exact eq⟩
  · have h := i.isLt
    unfold size at h
    split at h
    · rename_i yes
      refine ⟨List.replicate n true,List.length_replicate,Or.inl yes.1,?_⟩
      rw [answer,all_yes,ite_eq_right (Nat.not_le.mpr yes.2)]
      exact (show ways n k = i.val by omega)
    · omega

theorem fits (xs : List Bool) (k : Nat) (flag : Bool)
    (h : flag = true ∨ weight xs ≤ k) : encode k xs < size xs.length k flag := by
  by_cases wt : weight xs ≤ k
  · have lt := (round_trip xs k wt).1
    simp only [encode,answer,ite_eq_left wt,code,size]
    split <;> omega
  · have e := h.resolve_right wt
    have len := weight_bound xs
    have hi : k < xs.length := by omega
    simp [size,e,hi,encode,answer,wt,code]

theorem capacity_iff (n k : Nat) (flag : Bool) (bits : Nat) :
    Adequate n k flag bits ↔ size n k flag ≤ 2^bits := by
  constructor
  · rintro ⟨send,read,ok⟩
    let pick := fun i => Classical.choose (realizable n k flag i)
    have inv (i : Fin (size n k flag)) : code n k (read (send (pick i))) = i.val := by
      have h := Classical.choose_spec (realizable n k flag i)
      rw [ok _ h.1 h.2.1]
      exact h.2.2
    apply WispCapacity.capacity (fun i => send (pick i))
    intro i j eq
    exact Fin.ext ((inv i).symm.trans ((congrArg (fun x => code n k (read x)) eq).trans (inv j)))
  · intro enough
    let send : List Bool → Fin (2^bits) := fun xs =>
      ⟨encode k xs % (2^bits), Nat.mod_lt _ (Nat.two_pow_pos bits)⟩
    refine ⟨send,fun m => readCode n k m.val,?_⟩
    intro xs len promised
    subst n
    change readCode xs.length k (encode k xs % 2^bits) = _
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (fits xs k flag promised) enough)]
    exact (decode_encode k xs).1

-- Integer implementation of the ceiling logarithm for positive counts.
def width (m : Nat) : Nat := if m ≤ 1 then 0 else (m-1).log2 + 1

theorem width_iff (m b : Nat) : width m ≤ b ↔ m ≤ 2^b := by
  have pos := Nat.two_pow_pos b
  unfold width
  split
  · omega
  · have nz : m-1 ≠ 0 := by omega
    rw [Nat.succ_le_iff,Nat.log2_lt nz]
    omega

theorem exact_bits (n k : Nat) (flag : Bool) (b : Nat) :
    Adequate n k flag b ↔ width (size n k flag) ≤ b :=
  (capacity_iff n k flag b).trans (width_iff _ _).symm

-- The warning uses an extra bit exactly at a filled binary boundary.
theorem price (m : Nat) :
    width (m+1) = width m + (if m = 2^width m then 1 else 0) := by
  have full := (width_iff m (width m)).mp (Nat.le_refl _)
  have lower : width m ≤ width (m+1) := by
    rw [width_iff]
    have := (width_iff (m+1) (width (m+1))).mp (Nat.le_refl _)
    omega
  split
  · rename_i tight
    have upper : width (m+1) ≤ width m + 1 := by
      rw [width_iff,Nat.pow_succ]
      have := Nat.two_pow_pos (width m)
      omega
    have notle : ¬width (m+1) ≤ width m := by
      rw [width_iff]
      omega
    omega
  · have upper : width (m+1) ≤ width m := by rw [width_iff]; omega
    omega

theorem warning_cost (n k : Nat) :
    width (size n k true) = width (ways n k) +
      (if k < n ∧ ways n k = 2^width (ways n k) then 1 else 0) := by
  by_cases h : k < n
  · simp [size,h,price]
  · simp [size,h]

theorem no_violation_possible (n k : Nat) (h : n ≤ k) :
    size n k true = 2^n ∧ width (size n k true) = n := by
  have eq : size n k true = 2^n := by simp [size,Nat.not_lt.mpr h,saturated n k h]
  refine ⟨eq,?_⟩
  rw [eq]
  apply Nat.le_antisymm
  · rw [width_iff]; exact Nat.le_refl _
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((width_iff (2^n) (width (2^n))).mp (Nat.le_refl _))

-- Complementing a set of changes sends the short side to the long side.
private theorem edge (a : Nat) : ways (a+1) a + 1 = 2^(a+1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have step : ways (a+1+1) (a+1) = ways (a+1) (a+1) + ways (a+1) a := rfl
    rw [step, saturated _ _ (Nat.le_refl _), Nat.pow_succ 2 (a+1)]
    omega

theorem complementary (a b : Nat) :
    ways (a+b+1) a + ways (a+b+1) b = 2^(a+b+1) := by
  induction a generalizing b with
  | zero => simpa only [Nat.zero_add,zero_limit,Nat.add_comm 1] using edge b
  | succ a ih =>
    induction b with
    | zero => simpa only [Nat.add_zero,zero_limit] using edge (a+1)
    | succ b ihb =>
      have iha := ih (b+1)
      rw [show a+(b+1) = a+1+b by omega] at iha
      let n := a+1+b+1
      change ways (n+1) (a+1) + ways (n+1) (b+1) = 2^(n+1)
      rw [show ways (n+1) (a+1) = ways n (a+1) + ways n a from rfl,
          show ways (n+1) (b+1) = ways n (b+1) + ways n b from rfl, Nat.pow_succ]
      unfold n
      omega

theorem odd_half (m : Nat) :
    ways (2*m+1) m = 2^(2*m) ∧
    width (size (2*m+1) m false) = 2*m ∧
    width (size (2*m+1) m true) = 2*m+1 := by
  have e := complementary m m
  rw [← Nat.two_mul m, Nat.pow_succ] at e
  have half : ways (2*m+1) m = 2^(2*m) := by omega
  have cost : width (2^(2*m)) = 2*m := by
    have full := no_violation_possible (2*m) (2*m) (Nat.le_refl _)
    exact full.1 ▸ full.2
  have lo : m < 2*m+1 := by omega
  exact ⟨half,by simp [size,half,cost], by rw [warning_cost,half,cost]; simp [lo]⟩

theorem seventeen :
    ways 17 8 = 65536 ∧ width (size 17 8 false) = 16 ∧
      width (size 17 8 true) = 17 := odd_half 8

-- Streaming monitor: newest decision at the head. None is sticky.
def push (k : Nat) (s : Option (List Bool)) (b : Bool) : Option (List Bool) :=
  match s with
  | none => none
  | some prev => answer k (b::prev)

theorem push_answer (k : Nat) (xs : List Bool) (b : Bool) :
    push k (answer k xs) b = answer k (b::xs) := by
  by_cases ok : weight xs ≤ k
  · rw [answer,ite_eq_left ok]
    rfl
  · have h : ¬weight (b::xs) ≤ k := by rw [weight]; omega
    simp only [answer,ite_eq_right ok,push,ite_eq_right h]

def scan (k : Nat) (xs : List Bool) := xs.foldl (push k) (some [])

theorem streaming (k : Nat) (xs : List Bool) :
    scan k xs = answer k xs.reverse := by
  have step (rest history : List Bool) :
      rest.foldl (push k) (answer k history) = answer k (rest.reverse ++ history) := by
    induction rest generalizing history with
    | nil => rfl
    | cons x tail ih =>
      rw [List.foldl_cons,push_answer,ih,List.reverse_cons,List.append_assoc]
      rfl
  have init : answer k [] = some [] := by simp [answer, weight]
  simpa only [init, List.append_nil,scan] using step xs []

theorem weight_reverse (xs : List Bool) : weight xs.reverse = weight xs := by
  have add (a b : List Bool) : weight (a++b) = weight a + weight b := by
    induction a with
    | nil => simp [weight]
    | cons x tail ih => simp [weight,ih,Nat.add_assoc]
  induction xs with
  | nil => rfl
  | cons x tail ih => simp [List.reverse_cons,add,weight,ih,Nat.add_comm]

theorem overflow_iff (k : Nat) (xs : List Bool) :
    scan k xs = none ↔ k < weight xs := by
  rw [streaming,answer,weight_reverse]
  split <;> simp_all

theorem first_excess (xs : List Bool) (k : Nat) (h : weight xs = k) (b : Bool) :
    scan k xs ≠ none ∧ (scan k (xs ++ [b]) = none ↔ b = true) := by
  have last : weight (xs++[b]) = b.toNat + weight xs := by
    rw [← weight_reverse, List.reverse_append]
    simp [weight,weight_reverse]
  rw [ne_eq,overflow_iff,overflow_iff,h,last,h]
  cases b <;> simp

theorem sticky (xs suffix : List Bool) (k : Nat) (h : scan k xs = none) :
    scan k (xs++suffix) = none := by
  have stays (ys : List Bool) : ys.foldl (push k) none = none := by
    induction ys with
    | nil => rfl
    | cons x ys ih => exact ih
  unfold scan at *
  rw [List.foldl_append,h,stays]

-- Guarded packet and receiver. The payload is the rank in the legal range
-- or its first successor. Higher numbers and a needless warning are invalid.
def wire (k : Nat) (xs : List Bool) := code xs.length k (scan k xs)

inductive Reply where
  | subset (oldestFirst : List Bool)
  | overflow
  | invalid
  deriving DecidableEq

def receive (n k label : Nat) : Reply :=
  if label < size n k true then
    match readCode n k label with
    | some ys => .subset ys.reverse
    | none => .overflow
  else .invalid

theorem guarded_wire (k : Nat) (xs : List Bool) :
    wire k xs < size xs.length k true ∧
    receive xs.length k (wire k xs) =
      if weight xs ≤ k then .subset xs else .overflow := by
  have bound := fits xs.reverse k true (.inl rfl)
  have eq := (decode_encode k xs.reverse).1
  have w : wire k xs = encode k xs.reverse := by
    simp only [wire,streaming,encode,List.length_reverse]
  rw [List.length_reverse] at bound eq
  rw [w, receive,ite_eq_left bound,eq,answer,weight_reverse]
  by_cases ok : weight xs ≤ k <;> simp [ok, bound]

theorem reserved (n k label : Nat) (h : size n k true ≤ label) :
    receive n k label = .invalid := ite_eq_right (Nat.not_lt.mpr h)

-- A rolling Pascal row. Each entry stores (number of legal subsets, rank).
-- The separate weight test takes precedence over ranks when over budget.
def row (limit : Nat) : List Bool → Array (Nat × Nat)
  | [] => Array.replicate (limit+1) (1,0)
  | b::xs =>
    let prev := row limit xs
    Array.ofFn fun i : Fin (limit+1) =>
      let u := prev[i.val]?.getD (0,0)
      let v := prev[i.val-1]?.getD (0,0)
      (if i.val = 0 then 1 else u.1 + v.1, if b then u.1 + v.2 else u.2)

theorem row_ok (limit : Nat) (xs : List Bool) (j : Nat) (h : j ≤ limit) :
    (row limit xs)[j]? = some (ways xs.length j,rank j xs) := by
  induction xs generalizing j with
  | nil => simp [row,ways,rank,show j < limit+1 by omega]
  | cons b xs ih =>
    have hj : j < limit+1 := by omega
    have hp : j-1 ≤ limit := by omega
    rw [row,Array.getElem?_ofFn,dite_eq_left hj]
    simp only [ih j h, ih (j-1) hp, Option.getD_some, List.length_cons]
    cases j <;> cases b <;> simp [rank,ways]

def fast (k : Nat) (xs : List Bool) : Nat :=
  let entry := (row k xs.reverse)[k]?.getD (0,0)
  if weight xs ≤ k then entry.2 else entry.1

theorem fast_eq_wire (k : Nat) (xs : List Bool) : fast k xs = wire k xs := by
  simp only [fast,row_ok k xs.reverse k (Nat.le_refl _),Option.getD_some,
             wire,streaming,answer,weight_reverse,List.length_reverse]
  split <;> rfl

theorem fast_capacity (n k : Nat) :
    ((row k (List.replicate n false))[k]?.getD (0,0)).1 = ways n k := by
  simp only [row_ok _ _ _ (Nat.le_refl _), Option.getD_some, List.length_replicate]

end Window.K

#print axioms Window.K.zero_limit
#print axioms Window.K.increment
#print axioms Window.K.binomial_sum
#print axioms Window.K.positive
#print axioms Window.K.saturated
#print axioms Window.K.weight_bound
#print axioms Window.K.round_trip
#print axioms Window.K.every_rank
#print axioms Window.K.decode_encode
#print axioms Window.K.realizable
#print axioms Window.K.fits
#print axioms Window.K.capacity_iff
#print axioms Window.K.width_iff
#print axioms Window.K.exact_bits
#print axioms Window.K.price
#print axioms Window.K.warning_cost
#print axioms Window.K.no_violation_possible
#print axioms Window.K.complementary
#print axioms Window.K.odd_half
#print axioms Window.K.seventeen
#print axioms Window.K.push_answer
#print axioms Window.K.streaming
#print axioms Window.K.weight_reverse
#print axioms Window.K.overflow_iff
#print axioms Window.K.first_excess
#print axioms Window.K.sticky
#print axioms Window.K.guarded_wire
#print axioms Window.K.reserved
#print axioms Window.K.row_ok
#print axioms Window.K.fast_eq_wire
#print axioms Window.K.fast_capacity

import OddMultiple

namespace Window.Warning
open Window.K

theorem ways_mono_runs (k n t : Nat) (h : n ≤ t) : ways n k ≤ ways t k := by
  induction t with
  | zero => have : n = 0 := by omega
            exact this ▸ Nat.le_refl _
  | succ t ih =>
    by_cases d : n = t+1
    · rw [d]; exact Nat.le_refl _
    apply Nat.le_trans (ih (by omega))
    cases k with
    | zero => simp [zero_limit]
    | succ j =>
      rw [ways]
      exact Nat.le_add_right _ _

-- Every paid warning needs at least the binary depth of the halfway row.
theorem halfway_divides (n k : Nat) (h : Extra n k) : 2^(2*k) ∣ ways n k := by
  have lo := ways_mono_runs k (2*k+1) n (lower_half n k h)
  obtain ⟨_,b,hb⟩ := (power_iff n k).mp h
  rw [(odd_half k).1,hb] at lo
  rw [hb]
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lo)

-- The first hit, at every allowance, never runs out.
theorem first_hit (k : Nat) :
    Extra (2*k+1) k ∧ ∀ n, Extra n k → 2*k+1 ≤ n :=
  ⟨halfway k, fun n h => lower_half n k h⟩

namespace Odd

def depth (m : Nat) := (2*m).log2 + (total m).trailingZeros
def bound (m : Nat) := common m * 2^(depth m)

theorem bound_divides_limit (m : Nat) : bound m ∣ limit m :=
  Nat.mul_dvd_mul (common_dvd_product m) (Nat.dvd_refl _)

private theorem denom_odd (m : Nat) : denom m % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [denom,Nat.mul_mod,ih,show (2*m+3)%2=1 by omega]

theorem compact_divisor (m n : Nat) (pos : 0 < m) (h : Extra n (2*m+1)) :
    n+1 ∣ bound m := by
  obtain ⟨_,b,hb⟩ := (power_iff _ _).mp h
  have dv := clear_odd m n (common m) (Nat.dvd_refl _)
  rw [hb] at dv
  apply trim_twos dv
  intro over
  have bad := Nat.dvd_trans over (divisor m n pos h)
  change 2^(depth m + 1) ∣ denom m * 2^(depth m) at bad
  rw [Nat.pow_succ,Nat.mul_comm (2^(depth m))] at bad
  have even := Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos _) bad
  have nz := Nat.mod_eq_zero_of_dvd even
  rw [denom_odd] at nz
  contradiction

def candidate (m n : Nat) := 2*(2*m+1)+1 ≤ n ∧ n+1 ∣ bound m
instance (m n : Nat) : Decidable (candidate m n) := by unfold candidate; infer_instance

theorem compact_test (m n : Nat) (pos : 0 < m) :
    Extra n (2*m+1) ↔ candidate m n ∧
      (along n (2*m+1)).2 = 2^((along n (2*m+1)).2).log2 := by
  simp only [along_exact]
  constructor
  · intro h
    obtain ⟨_,b,hb⟩ := (power_iff _ _).mp h
    exact ⟨⟨lower_half _ _ h,compact_divisor _ _ pos h⟩, by rw [hb,Nat.log2_two_pow]⟩
  · rintro ⟨⟨lo,_⟩,eq⟩
    exact (power_iff _ _).mpr ⟨by omega,_,eq⟩

-- Any supplied factorization works. The proof checks the product.
-- Pairwise coprime factors give a list without duplicates. Repetitions are harmless.
def factors (a : Nat) := (List.range (a+1)).filter fun d => decide (d ∣ a)

theorem factors_iff (a x : Nat) (ha : 0 < a) : x ∈ factors a ↔ x ∣ a := by
  simp only [factors,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd ha h),h⟩⟩

def products : List Nat → List Nat
  | [] => [1]
  | a::as => (factors a).flatMap fun d => (products as).map (d * ·)

theorem products_iff (l : List Nat) (x : Nat) (hl : 0 < l.prod) :
    x ∈ products l ↔ x ∣ l.prod := by
  induction l generalizing x with
  | nil =>
    simp only [products,List.mem_singleton,List.prod_nil]
    exact ⟨fun e => e ▸ Nat.dvd_refl _,fun d => Nat.dvd_one.mp d⟩
  | cons a as ih =>
    rw [List.prod_cons] at hl
    have ha := Nat.pos_of_mul_pos_right hl
    have hb := Nat.pos_of_mul_pos_left hl
    rw [products,List.mem_flatMap,List.prod_cons,Nat.dvd_mul]
    constructor
    · rintro ⟨u,h,hu⟩
      obtain ⟨v,hv,e⟩ := List.mem_map.mp hu
      exact ⟨u,v,(factors_iff a u ha).mp h,(ih v hb).mp hv,e⟩
    · rintro ⟨u,v,hu,hv,e⟩
      exact ⟨u,(factors_iff a u ha).mpr hu,List.mem_map.mpr ⟨v,(ih v hb).mpr hv,e⟩⟩

def rows (m : Nat) (l : List Nat) :=
  ((products l).filter fun x => decide (2*(2*m+1)+2 ≤ x)).map (·-1)

theorem rows_iff (m n : Nat) (l : List Nat) (h : l.prod = bound m) :
    n ∈ rows m l ↔ candidate m n := by
  have hl : 0 < l.prod := h.symm ▸ Nat.mul_pos (common_pos m) (Nat.two_pow_pos (depth m))
  simp only [rows,List.mem_map,List.mem_filter,decide_eq_true_eq,fun x => products_iff l x hl,h]
  constructor
  · rintro ⟨x,⟨d,ge⟩,e⟩
    exact ⟨by omega,by rwa [show n+1=x by omega]⟩
  · rintro ⟨lo,d⟩
    exact ⟨n+1,⟨d,by omega⟩,by omega⟩

def hits (m : Nat) (l : List Nat) :=
  (rows m l).filter fun n =>
    let s := (along n (2*m+1)).2
    decide (s = 2^s.log2)

theorem hits_iff (m n : Nat) (pos : 0 < m) (l : List Nat) (h : l.prod = bound m) :
    n ∈ hits m l ↔ Extra n (2*m+1) := by
  simp only [hits,List.mem_filter,decide_eq_true_eq,rows_iff m n l h]
  exact (compact_test m n pos).symm

-- Build factors directly from the LCM increments. Coalescing a repeated
-- factor changes only the enumeration cost. The product is preserved.
def combineFactor (x : Nat) : List Nat → List Nat
  | [] => if x=1 then [] else [x]
  | a::as => if Nat.gcd a x = 1 then a :: combineFactor x as else (x*a) :: as

theorem combine_prod (x : Nat) (l : List Nat) :
    (combineFactor x l).prod = x*l.prod := by
  induction l with
  | nil =>
    rw [combineFactor]
    split <;> simp_all
  | cons a as ih =>
    rw [combineFactor]
    split
    · simp only [List.prod_cons, ih,Nat.mul_left_comm]
    · simp only [List.prod_cons,Nat.mul_assoc]

def oddParts : Nat → List Nat
  | 0 => []
  | m+1 => combineFactor (common (m+1) / common m) (oddParts m)

theorem oddParts_prod (m : Nat) : (oddParts m).prod = common m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [oddParts, combine_prod, ih,Nat.div_mul_cancel]
    exact Nat.dvd_lcm_left _ _

def parts (m : Nat) := 2^(depth m) :: oddParts m

theorem parts_prod (m : Nat) : (parts m).prod = bound m := by
  rw [parts,List.prod_cons,oddParts_prod,Nat.mul_comm]
  rfl

-- One executable list, with no factorization supplied by the caller.
-- The parameter m indexes the allowed number of swaps, k = 2m+1.
def winners (m : Nat) := hits m (parts m)

theorem winners_iff (m n : Nat) (pos : 0 < m) :
    n ∈ winners m ↔ Extra n (2*m+1) :=
  hits_iff m n pos (parts m) (parts_prod m)

-- m = 0 has no such finite stopping point. The one-swap column
-- contains an arbitrarily high paid warning.
theorem one_unbounded (t : Nat) : ∃ n, t < n ∧ Extra n 1 := by
  have hi := Nat.lt_two_pow_self (n := t+1)
  refine ⟨2^(t+2)-1,?_,?_⟩
  · rw [Nat.pow_succ]
    omega
  · apply (one_iff _).mpr
    exact ⟨t+2,by omega,Nat.sub_add_cancel (Nat.two_pow_pos _)⟩

-- If we mistakenly tried to apply the rule to m=0 the starting row
-- would already be missing. At m=1 we retain the exceptional 23.
theorem range_controls :
    winners 0 = [] ∧ winners 1 = [7,23] := by decide +kernel

end Odd
end Window.Warning

#print axioms Window.Warning.ways_mono_runs
#print axioms Window.Warning.halfway_divides
#print axioms Window.Warning.first_hit
#print axioms Window.Warning.Odd.bound_divides_limit
#print axioms Window.Warning.Odd.compact_divisor
#print axioms Window.Warning.Odd.compact_test
#print axioms Window.Warning.Odd.factors_iff
#print axioms Window.Warning.Odd.products_iff
#print axioms Window.Warning.Odd.rows_iff
#print axioms Window.Warning.Odd.hits_iff
#print axioms Window.Warning.Odd.combine_prod
#print axioms Window.Warning.Odd.oddParts_prod
#print axioms Window.Warning.Odd.parts_prod
#print axioms Window.Warning.Odd.winners_iff
#print axioms Window.Warning.Odd.one_unbounded
#print axioms Window.Warning.Odd.range_controls

import PrimeRoutes
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Four columns from inside Pascal's row 210. The question is whether
their joint gcd is 1. Repetitions and the empty list are allowed. -/
namespace PrimeWorkshop.FourColumns

def forced : List ℕ := [2,7,103,5,13,3,11,19,23]
def last : List ℕ := [29,41,67,191,193,197,199]
def residual : ℕ := 115124202876307

def coefficient : ℕ → ℕ
  | 0 => 1
  | k+1 => coefficient k * (210-k) / (k+1)

def columns := (List.range 105).map fun j => coefficient (j+1)

def next (test : List ℕ) (g : ℕ) := test.find? fun p => g % p == 0

def scan (test : List ℕ) (extra : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, g => g == 1 || extra g || (next test g).isSome
  | k+1, g =>
    match next test g with
    | none => g == 1
    | some p => columns.all fun c => c % p == 0 || scan test extra k (Nat.gcd g c)

def exceptional (g : ℕ) := g == residual

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem checked : scan forced exceptional 4 0 = true := by decide +kernel

/-- Consecutive coefficients, computed by an exact division. -/
theorem correct (i : ℕ) : coefficient i = Nat.choose 210 i := by
  induction i with
  | zero => simp [coefficient]
  | succ n ih =>
    rw [coefficient,ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos n)]

theorem inside (i : ℕ) (h : 0 < i ∧ i < 210) : coefficient i ∈ columns := by
  have first (j : ℕ) (lo : 0 < j) (hi : j ≤ 105) : coefficient j ∈ columns := by
    exact List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel lo]⟩
  by_cases l : i ≤ 105
  · exact first i h.1 l
  have mirror : coefficient i = coefficient (210-i) := by
    rw [correct,correct,Nat.choose_symm (by omega)]
  rw [mirror]
  exact first _ (by omega) (by omega)

def joint (g : ℕ) (xs : List ℕ) := xs.foldr Nat.gcd g

theorem divisor (xs : List ℕ) (d g : ℕ) :
    d ∣ joint g xs ↔ d ∣ g ∧ ∀ i ∈ xs, d ∣ i := by
  induction xs with
  | nil => simp [joint]
  | cons i xs ih =>
    change d ∣ Nat.gcd i (joint g xs) ↔ _
    rw [Nat.dvd_gcd_iff,ih,List.forall_mem_cons]
    tauto

theorem consume {x : ℕ} {xs : List ℕ} (mem : x ∈ xs) (g : ℕ) :
    ∃ ys ⊆ xs, xs.length = ys.length+1 ∧ joint g xs = joint (Nat.gcd g x) ys := by
  obtain ⟨front,back,rfl⟩ := List.append_of_mem mem
  refine ⟨front++back,?_,by simp;omega,?_⟩
  · intro i hi
    simp at hi ⊢
    tauto
  have equivalence (d : ℕ) :
      d ∣ joint g (front ++ x :: back) ↔ d ∣ joint (Nat.gcd g x) (front ++ back) := by
    simp only [divisor,List.forall_mem_append,List.forall_mem_cons,Nat.dvd_gcd_iff]
    tauto
  exact Nat.dvd_antisymm ((equivalence _).mp (dvd_refl _)) ((equivalence _).mpr (dvd_refl _))

theorem chosen {test : List ℕ} {g p : ℕ} (h : next test g = some p) : p ∈ test ∧ p ∣ g := by
  unfold next at h
  have hgood := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hgood)⟩

/-- A surviving forced prime needs a column eliminating it in any
exceptional panel. Branch on that column, wherever it occurs in the list. -/
theorem sound (test : List ℕ) (extra : ℕ → Bool) (k g : ℕ) (pass : scan test extra k g = true) (xs : List ℕ)
    (valid : xs ⊆ columns) (size : xs.length ≤ k) (avoid : ∀ p ∈ test, ¬p ∣ joint g xs) :
    joint g xs = 1 ∨ extra (joint g xs) = true := by
  induction k generalizing g xs with
  | zero =>
    have nil : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    cases h : next test g with
    | none =>
      simp only [scan,h,Option.isSome_none,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at pass
      exact pass
    | some p =>
      obtain ⟨mem,dvd⟩ := chosen h
      exact (avoid p mem dvd).elim
  | succ k ih =>
    cases h : next test g with
    | none =>
      have e : g=1 := by simpa [scan,h] using pass
      left
      exact Nat.dvd_one.mp (e ▸ ((divisor xs (joint g xs) g).mp (dvd_refl _)).1)
    | some p =>
      obtain ⟨mem,dvd⟩ := chosen h
      have lost : ¬∀ i ∈ xs, p ∣ i := fun q =>
        avoid p mem ((divisor ..).mpr ⟨dvd,q⟩)
      push Not at lost
      obtain ⟨x,hx,miss⟩ := lost
      obtain ⟨ys,sub,len,eq⟩ := consume hx g
      rw [eq] at avoid ⊢
      simp only [scan,h,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at pass
      have good := (pass x (valid hx)).resolve_left (fun eq => miss (Nat.dvd_of_mod_eq_zero eq))
      exact ih _ good ys (List.Subset.trans sub valid) (by omega) avoid

def panel (ids : List ℕ) := joint 0 (ids.map coefficient)
def legal (ids : List ℕ) := ids.length ≤ 4 ∧ ∀ i ∈ ids, 0 < i ∧ i < 210

theorem exception (ids : List ℕ) (ok : legal ids) (avoid : ∀ p ∈ forced, ¬p ∣ panel ids) :
    panel ids = 1 ∨ panel ids = residual := by
  have e : (ids.map coefficient).length ≤ 4 := by simpa using ok.1
  suffices h : ids.map coefficient ⊆ columns by
    simpa [panel,exceptional] using sound forced exceptional 4 0 checked (ids.map coefficient) h e avoid
  intro x h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact inside _ (ok.2 _ hi)

/-- A palette may contain any prime labels. Witnesses must be primes. -/
def covers (D : Finset ℕ) :=
  ∀ ids, legal ids → panel ids ≠ 1 → ∃ p ∈ D, p.Prime ∧ p ∣ panel ids

def need := forced.toFinset
def options := last.toFinset

def witness : ℕ → List ℕ
  | 2 => [1,7,30]
  | 3 => [1,7,80]
  | 5 => [1,7,18]
  | 7 => [1,2,30]
  | 11 => [2,5,7,39]
  | 13 => [3,7,77,80]
  | 19 => [2,30,56]
  | 23 => [4,39,56,80]
  | 103 => [5,39,49,66]
  | _ => []

theorem table : ∀ p ∈ forced, Nat.Prime p ∧ legal (witness p) ∧ panel (witness p) = p := by
  unfold legal
  decide +kernel

theorem hard :
    legal [23,39,80,105] ∧ panel [23,39,80,105] = residual ∧
    legal [25,39,66,105] ∧ panel [25,39,66,105] = residual := by
  unfold legal
  decide +kernel

theorem options_prime : PrimeRoutes.valid options := by
  unfold PrimeRoutes.valid
  decide +kernel

theorem factors {p : ℕ} (prime : p.Prime) : p ∣ residual ↔ p ∈ options := by
  rw [show residual = PrimeRoutes.code options by decide +kernel]
  exact PrimeRoutes.named options_prime prime

/-- An exact test for any set of prime labels asked to detect a common
prime on every list of at most four inside entries. -/
theorem iff_cover (D : Finset ℕ) :
    covers D ↔ need ⊆ D ∧ ∃ p ∈ options, p ∈ D := by
  constructor
  · intro ok
    constructor
    · intro p hp
      obtain ⟨prime,legalI,eq⟩ := table p (List.mem_toFinset.mp hp)
      obtain ⟨q,mem,pq,d⟩ := ok _ legalI (by rw [eq]; exact prime.ne_one)
      rw [eq] at d
      have e := (prime.dvd_iff_eq pq.ne_one).mp d
      exact e.symm ▸ mem
    obtain ⟨q,mem,pq,d⟩ := ok _ hard.1 (by rw [hard.2.1];decide)
    rw [hard.2.1] at d
    exact ⟨q,(factors pq).mp d,mem⟩
  rintro ⟨must,p,possible,mem⟩ ids ok bad
  by_cases h : ∃ q ∈ forced, q ∣ panel ids
  · obtain ⟨q,hq,d⟩ := h
    exact ⟨q,must (List.mem_toFinset.mpr hq),(table q hq).1,d⟩
  push Not at h
  have e := (exception ids ok h).resolve_left bad
  have pr := options_prime p possible
  exact ⟨p,mem,pr,by rw [e];exact (factors pr).mpr possible⟩

theorem costs (p : ℕ) (hp : p ∈ options) :
    covers (insert p need) ∧ (insert p need).card = 10 := by
  have dis : Disjoint need options := by decide +kernel
  exact ⟨(iff_cover ..).mpr ⟨Finset.subset_insert ..,p,hp,Finset.mem_insert_self ..⟩,
    by rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp dis hp)];decide +kernel⟩

theorem minimum {D : Finset ℕ} (ok : covers D) :
    10 ≤ D.card ∧ (D.card = 10 ↔ ∃ p ∈ options, D = insert p need) := by
  obtain ⟨sub,p,hp,mem⟩ := (iff_cover ..).mp ok
  have incl := Finset.insert_subset mem sub
  have price := (costs p hp).2
  have low := Finset.card_le_card incl
  refine ⟨by omega,?_,?_⟩
  · intro ten
    exact ⟨p,hp,(Finset.eq_of_subset_of_card_le incl (by omega)).symm⟩
  · rintro ⟨q,hq,rfl⟩
    exact (costs _ hq).2

theorem keep41 (D : Finset ℕ) (ok : covers D) (opt : D.card = 10) :
    41 ∈ D ↔ D = insert 41 need := by
  obtain ⟨p,_,rfl⟩ := (minimum ok).2.mp opt
  constructor
  · intro mem
    obtain rfl := (Finset.mem_insert.mp mem).resolve_right (by decide +kernel)
    rfl
  intro eq
  rw [eq]
  exact Finset.mem_insert_self ..

theorem meanings (ids : List ℕ) : panel ids = (ids.map (Nat.choose 210)).foldr Nat.gcd 0 := by
  simp [panel,joint,funext correct]

theorem seven : options.card = 7 := by decide +kernel

end PrimeWorkshop.FourColumns

import PriceCard
import CollatzMarks.Seventh.Lift
import CleanPeaches.Translation.Permits

/-! A card carries a subset of the next two ternary digits.
The exact price and a yes/no budget question have different answers. -/
namespace PriceCardProof
open CollatzMarks CollatzMarks.Seventh PriceCard PriceCard.Result
open CleanPeaches.Layer
variable {s d m k : ℕ}

def accepts (s b k : ℕ) := VisitRay.By (branch s k) b 7

private theorem matching (ok : s∈casesLeft) (k : ℕ) :
    (fits 13 (result s k)=true ↔ firstPrice s k=13) ∧
    (fits 14 (result s k)=true ↔ firstPrice s k≠0) := by
  have table : ∀ i ∈ casesLeft, ∀ j ∈ List.range 9,
      (fits 13 (result i j)=true ↔ firstPrice i j=13) ∧
      (fits 14 (result i j)=true ↔ firstPrice i j≠0) := by decide +kernel
  have test := table s ok (k%9) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa only [result,firstPrice,Nat.mod_mod,Nat.mod_mod_of_dvd k (by decide : 3∣9)] using test

theorem price (ok : s ∈ casesLeft) (cap : d≤14) (k : ℕ) :
    fits d (result s k)=true ↔ accepts s d k := by
  change s∈indices at ok
  obtain ⟨a,b⟩ := costs ok k
  have old := below ok k
  unfold accepts
  rcases (show d≤12 ∨ d=13 ∨ d=14 by omega) with h|rfl|rfl
  · refine iff_of_false ?_ (fun yes => old (Seventh.more h yes))
    cases result s k <;> simp [fits] <;> omega
  · exact (matching ok k).1.trans a.symm
  exact (matching ok k).2.trans b.symm

def reading (m k : ℕ) := k%m
def blank (_ : ℕ) := ()

theorem choices (modulus : m∣9) (s k : ℕ) (v : Result) :
    v ∈ answers s m (k%m) ↔ ∃ j, reading m j=reading m k ∧ result s j=v := by
  simp only [answers,List.mem_eraseDups,List.mem_map,List.mem_filter,
    List.mem_range,beq_iff_eq,reading]
  constructor
  · rintro ⟨j,⟨_,h⟩,e⟩
    exact ⟨j,h,e⟩
  rintro ⟨j,h,rfl⟩
  refine ⟨j%9,⟨Nat.mod_lt _ (by decide),by rwa [Nat.mod_mod_of_dvd j modulus]⟩,?_⟩
  simp only [result,Nat.mod_mod,Nat.mod_mod_of_dvd _ (by decide : 3∣9)]

theorem all_answers (ok : s∈casesLeft) (cap : d≤14) (modulus : m∣9) (k : ℕ) (b : Bool) :
    (∀ v ∈ answers s m (k%m), fits d v=b) ↔
      Permits (reading m) blank (fun j => accepts s d j ↔ b=true) k := by
  constructor
  · intro same j eq _
    have h := same _ ((choices modulus ..).mpr ⟨j,eq,rfl⟩)
    rw [←price ok cap,h]
  intro report v mem
  obtain ⟨j,eq,rfl⟩ := (choices modulus ..).mp mem
  exact Bool.eq_iff_iff.mpr ((price ok cap j).trans (report j eq rfl))

theorem report (ok : s∈casesLeft) (cap : d≤14) (modulus : m∣9) (k : ℕ) :
    let msg := verdict d (answers s m (k%m))
    (msg="yes" ↔ Permits (reading m) blank (accepts s d) k) ∧
    (msg="no" ↔ Permits (reading m) blank (fun j => ¬accepts s d j) k) ∧
    (msg="open" ↔ OpenAt (reading m) blank (accepts s d) k) := by
  let xs := answers s m (k%m)
  have yes : xs.all (fits d)=true ↔ Permits (reading m) blank (accepts s d) k := by
    simpa only [List.all_eq_true,iff_true] using all_answers ok cap modulus k true
  have no : xs.any (fits d)=false ↔ Permits (reading m) blank (fun j => ¬accepts s d j) k := by
    rw [List.any_eq_false]
    simpa [xs] using all_answers ok cap modulus k false
  have witness : result s k∈xs := (choices modulus ..).mpr ⟨k,rfl,rfl⟩
  have nonempty : xs.isEmpty=false := by
    cases e : xs.isEmpty
    · rfl
    simp [List.isEmpty_iff.mp e] at witness
  have agree : xs.all (fits d)=true → xs.any (fits d)=true :=
    fun h => List.any_eq_true.mpr ⟨_,witness,List.all_eq_true.mp h _ witness⟩
  dsimp only
  rw [OpenAt,←yes,←no,verdict]
  rw [show answers s m (k%m)=xs from rfl,nonempty]
  cases h : xs.all (fits d) <;> cases w : xs.any (fits d) <;>
    first | decide | simp [h,w] at agree

open CleanPeaches.CorpusReceipt

/-- An exact answer may distinguish prices 13 and 14 and a miss
through 14. The last label leaves the higher-price question open. -/
def Enough (s width : ℕ) :=
  ∃ tag : ℕ → Fin (2^width), Decodes blank (result s) tag

theorem two (s : ℕ) : Enough s 2 := by
  let code : Result → Fin (2^2)
    | thirteen => 0
    | .fourteen => 1
    | later => 2
  have inj : Function.Injective code := by
    intro a b
    cases a <;> cases b <;> decide
  exact ⟨code ∘ result s,(decodes_iff ..).mpr (fun _ _ _ h => inj h)⟩

theorem needs_two (w : ℕ) (enough : Enough 223 w) : 2≤w := by
  obtain ⟨tag,ok⟩ := enough
  have three : Function.Injective (fun i : Fin 3 => tag i.val) := by
    intro a b h
    have same := (decodes_iff ..).mp ok a.val b.val rfl h
    have sep : ∀ x y : Fin 3, result 223 x.val=result 223 y.val → x=y := by decide +kernel
    exact sep _ _ same
  have cap := Fintype.card_le_of_injective _ three
  rw [Fintype.card_fin,Fintype.card_fin] at cap
  by_contra! lt
  interval_cases w <;> norm_num at cap

theorem needs_one : Enough 361 1 ∧ ¬Enough 361 0 := by
  constructor
  · refine ⟨fun j => if j%3=2 then 1 else 0,(decodes_iff ..).mpr ?_⟩
    intro a b _ eq
    simp only [result,if_true]
    split_ifs at * <;> first | rfl | contradiction
  rintro ⟨tag,ok⟩
  have h := (decodes_iff ..).mp ok 0 2 rfl (@Subsingleton.elim (Fin 1) _ (tag 0) (tag 2))
  exact (by decide : result 361 0 ≠ result 361 2) h

theorem needs_none : Decodes blank (accepts 361 14) blank := by
  have yes (j : ℕ) : accepts 361 14 j :=
    (price (by decide +kernel) (by decide) j).mp (by simp [result]; split <;> decide)
  exact (decodes_iff ..).mpr fun x y _ _ => propext (iff_of_true (yes x) (yes y))

#print axioms PriceCardProof.price
#print axioms PriceCardProof.report
#print axioms PriceCardProof.needs_none
#print axioms PriceCardProof.needs_one
#print axioms PriceCardProof.needs_two
#print axioms PriceCardProof.two
end PriceCardProof

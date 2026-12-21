import Online
import Mathlib.Data.Fintype.EquivFin

/- The event index is public. The accumulated credit is write-only to
   the controller. Identical private states at the same time must give
   the same increment and next state for either input. -/
noncomputable section
namespace PrivateState
open Online Classical

def pay (F : Profile) (h : History) (x : Bool) : ℝ :=
  if x then delta F (hits h) else 0

def consistent {S : Type} (n : ℕ) (F : Profile) (record : History → S) :=
  ∀ h g : History, h.length = g.length → h.length<n → record h = record g →
    ∀ b : Bool, pay F h b = pay F g b ∧ record (h++[b]) = record (g++[b])

/-- The row of later increments, padded with zero outside the horizon.
    Its length inside the horizon is the number of remaining events. -/
def row (n : ℕ) (F : Profile) (i j : ℕ) : ℕ → ℝ :=
  fun k => if i+k<n then delta F (j+k) else 0

def signature (n : ℕ) (F : Profile) (h : History) :=
  row n F h.length (hits h)

theorem number_paid (F : Profile) (h : History) (b : Bool) :
    pay F h b = F (hits (h++[b])) - F (hits h) := by
  cases b <;> simp [pay,delta,pass_hits,true_hits]

theorem future {S : Type} {n : ℕ} {F : Profile} {record : History → S}
    (p : consistent n F record) (k : ℕ) (h g : History) (t : h.length = g.length)
    (e : record h = record g) (l : h.length+k<n) :
    delta F (hits h+k) = delta F (hits g+k) := by
  induction k generalizing h g with
  | zero =>
    have c := p h g t (by omega) e true
    simpa [pay] using c.1
  | succ k ih =>
    obtain ⟨_,a⟩ := p h g t (by omega) e true
    have h₁ := ih _ _ (by simp [t]) a (by simp;omega)
    rw [true_hits,true_hits] at h₁
    rwa [show hits h+k.succ=hits h+1+k by omega,
         show hits g+k.succ=hits g+1+k by omega]

theorem necessary {S : Type} {n : ℕ} {F : Profile} {record : History → S}
    (p : consistent n F record) {h g : History} (t : h.length = g.length)
    (e : record h = record g) : signature n F h = signature n F g := by
  funext k
  simp only [signature,row,← t]
  split
  · exact future p k h g t e (by assumption)
  · rfl

theorem sufficient (n : ℕ) (F : Profile) : consistent n F (signature n F) := by
  intro h g t l e b
  constructor
  · have q := congrFun e 0
    simp [signature,row,← t,l] at q
    simp [pay,q]
  · funext k
    have shifted := congrFun e (k+1)
    have old := congrFun e k
    cases b
    · simp only [signature,row,List.length_append,List.length_cons,List.length_nil,
        pass_hits,Nat.zero_add,← t]
      simp only [signature,row,← t] at old
      split
      · rename_i u
        simpa [show h.length+k<n by omega] using old
      · rfl
    · simp only [signature,row,List.length_append,List.length_cons,List.length_nil,
        true_hits,Nat.zero_add,← t]
      simp only [signature,row,← t] at shifted
      simpa only [show h.length+1+k=h.length+(k+1) by omega,
        show hits h+1+k=hits h+(k+1) by omega,
        show hits g+1+k=hits g+(k+1) by omega] using shifted

/-- Any renaming, including a different injective compression at
    each public time, preserves the optimal partition. -/
theorem rename {S : Type} {n : ℕ} {F : Profile} (r : History → S)
    (exactly : ∀ h g : History, h.length = g.length → h.length ≤ n →
      (r h = r g ↔ signature n F h = signature n F g)) : consistent n F r := by
  intro h g t l e b
  have q := sufficient n F h g t l ((exactly h g t l.le).mp e) b
  exact ⟨q.1,(exactly _ _ (by simp [t]) (by simp;omega)).mpr q.2⟩

def rows (n : ℕ) (F : Profile) (i : ℕ) :=
  (Finset.range (i+1)).image (row n F i)

theorem member (n : ℕ) (F : Profile) (h : History) :
    signature n F h ∈ rows n F h.length :=
  Finset.mem_image.mpr ⟨hits h,Finset.mem_range.mpr (Nat.lt_succ_of_le (hits_bound h)),rfl⟩

theorem exists_history {n i : ℕ} {F : Profile} (a : ↥(rows n F i)) :
    ∃ h : History, h.length = i ∧ signature n F h = a.val := by
  obtain ⟨j,hj,p⟩ := Finset.mem_image.mp a.property
  have u := length_of (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  exact ⟨_,u,by rw [signature,u,hits_of,p]⟩

theorem lower {n k : ℕ} {F : Profile} {r : History → Fin k}
    (p : consistent n F r) (i : ℕ) : (rows n F i).card ≤ k := by
  choose h l s using (exists_history (n:=n) (i:=i) (F:=F))
  have inj : Function.Injective (fun a => r (h a)) := by
    intro a b e
    apply Subtype.ext
    rw [← s,← s]
    exact necessary p ((l a).trans (l b).symm) e
  simpa using Fintype.card_le_of_injective _ inj

theorem enough {n k : ℕ} {F : Profile} (fits : ∀ i, i ≤ n → (rows n F i).card ≤ k) :
    ∃ r : History → Fin k, consistent n F r := by
  have available (i : ℕ) (hi : i ≤ n) :
      ∃ f : ↥(rows n F i) → Fin k, Function.Injective f := by
    have m : Fintype.card ↥(rows n F i) ≤ k := by simpa using fits i hi
    let e := Fintype.equivFin ↥(rows n F i)
    exact ⟨fun a => Fin.castLE m (e a),fun _ _ h => e.injective (Fin.ext (congrArg (@Fin.val k) h))⟩
  choose f inj using available
  let init := f 0 (Nat.zero_le _) ⟨_,member n F []⟩
  let recode (i : ℕ) (x : ℕ → ℝ) :=
    if p : i ≤ n ∧ x ∈ rows n F i then f i p.1 ⟨x,p.2⟩ else init
  let r (h : History) := recode h.length (signature n F h)
  refine ⟨r,rename r ?_⟩
  intro h g t l
  change recode h.length (signature n F h) = recode g.length (signature n F g) ↔ _
  rw [← t]
  have u : signature n F g ∈ rows n F h.length := by rw [t]; exact member _ _ _
  constructor
  · intro eq
    unfold recode at eq
    rw [dite_eq_left ⟨l,member n F h⟩,dite_eq_left ⟨l,u⟩] at eq
    exact congrArg Subtype.val (inj h.length l eq)
  · intro eq
    rw [eq]

theorem exact_width (n k : ℕ) (F : Profile) :
    (∃ r : History → Fin k, consistent n F r) ↔ ∀ i, i ≤ n → (rows n F i).card ≤ k :=
  ⟨fun ⟨_,h⟩ i _ => lower h i,enough⟩

end PrivateState

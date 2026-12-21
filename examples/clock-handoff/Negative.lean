import StayOpen
import Slice

/- Each mixed word ending in change has a complement ending in a
   hold and containing a past change. Exactly these complements have
   zero weight at the two-endpoint minimum. -/
noncomputable section
namespace Negative
open RingJob Origin Slice Finset Flow TwoEnds Endpoints
variable {h : ℕ} [NeZero h] {t : ℕ}

def date (x : Word h) :=
  if x 0 then h else (lit x).sup Fin.val

def pair (x : Word h) := (date x,changes x)

def opposite (x : Word h) : Word h := fun i => !x i

def weight (v : Pattern.Rates) (x : Word h) := v h (date x)

theorem bound (x : Word h) : (lit x).sup Fin.val < h := by
  have pos : 0<h := Nat.pos_of_ne_zero (NeZero.ne h)
  have e : (lit x).sup Fin.val ≤ h-1 :=
    Finset.sup_le (fun i _ => by have := i.isLt;omega)
  omega

theorem ends_on_change (x : Word h) : date x=h ↔ x 0=true := by
  have e := bound x
  rw [date]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (by omega) (by assumption)

theorem fits_clock {x : Word h} (p : marked x) : pair x=report x := by
  rw [pair,(ends_on_change _).mpr p.1,report]

theorem zero {x : Word h} : date x=0 ↔ ∀ i, x i=false := by
  constructor
  · intro g i
    have l : x 0=false := by
      cases y : x 0 with
      | false => rfl
      | true =>
        have e := (ends_on_change x).mpr y
        have h0 := NeZero.ne h
        omega
    cases t : x i with
    | false => rfl
    | true =>
      have u := le_sup (f:=Fin.val) (Slice.member.mpr t)
      simp only [date,l,Bool.false_eq_true,ite_false] at g
      have p : i=0 := Fin.ext (by rw [Fin.val_zero];omega)
      subst i
      rw [t] at l
      contradiction
  intro e
  have empty : lit x=∅ := by ext i;simp [Slice.member,e]
  simp [date,e,empty]

theorem time (x : Word h) : date x ≤ h := by
  have v := bound x
  unfold date
  split <;> omega

theorem missing {x : Word h} :
    marked (opposite x) ↔ 0<date x ∧ date x<h := by
  have e := ends_on_change x
  have g := time x
  constructor
  · rintro ⟨p,i,m⟩
    have low : date x≠0 := by
      intro l
      simp [opposite,zero.mp l i] at m
    have high : date x≠h := by
      intro l
      simp [opposite,e.mp l] at p
    omega
  rintro ⟨p,q⟩
  refine ⟨?_,?_⟩
  · have u : x 0≠true := fun hit => Nat.ne_of_lt q (e.mpr hit)
    simp [opposite,u]
  by_contra! all
  have quiet : ∀ i, x i=false := fun i => by simpa [opposite] using all i
  exact Nat.ne_of_gt p (zero.mpr quiet)

omit [NeZero h] in
theorem twice (x : Word h) : opposite (opposite x)=x := by
  funext i
  simp [opposite]

theorem terminal_mass {v : Pattern.Rates} (p : present v t (capacity t)) :
    v (t+1) (t+1)=amount t := by
  have e := TwoEnds.total p.1 t
  rw [(tight p).2] at e
  have a : (2:ℝ)^t*amount t+amount t=1 := by
    have u : 0 < (2:ℝ)^t+1 := by positivity
    rw [amount,capacity,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    field_simp
  exact mul_left_cancel₀ (show (2:ℝ)^t≠0 by positivity) (by linarith)

theorem absent_iff {v : Pattern.Rates} (p : present v t (capacity t)) (x : Word (t+1)) :
    weight v x=0 ↔ marked (opposite x) := by
  have z : 0 < amount t := by unfold amount capacity; positivity
  rw [weight,missing]
  have u := time x
  by_cases e : date x=t+1
  · rw [e,terminal_mass p]
    exact iff_of_false z.ne' (by omega)
  rw [at_first p (i:=date x) (by omega)]
  split
  · exact iff_of_false z.ne' (by omega)
  exact iff_of_true rfl (by omega)

theorem price_of_words (t : ℕ) :
    (univ.filter (fun x : Word (t+1) => x 0=true)).card=2^t := by
  let add := fun w : Word t => (Fin.cons (α:=fun _ => Bool) true w : Word (t+1))
  have a : univ.filter (fun x : Word (t+1) => x 0=true)=univ.image add := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro endMark
      refine ⟨fun i => x i.succ,?_⟩
      funext i
      cases i using Fin.cases <;> simp [add,endMark]
    rintro ⟨w,rfl⟩
    simp [add]
  have inj : Function.Injective add := by
    intro x y g
    funext i
    simpa [add] using congrFun g i.succ
  rw [a,card_image_of_injective _ inj,card_univ]
  simp [Word]

instance dec (x : Word h) : Decidable (marked x) := by unfold marked;infer_instance

theorem mixed_count (t : ℕ) :
    (univ.filter (fun x : Word (t+1) => marked x)).card=2^t-1 := by
  have e : univ.filter (fun x : Word (t+1) => marked x) =
      (univ.filter (fun x : Word (t+1) => x 0=true)).erase (fun _ => true) := by
    ext x
    rw [mem_filter,mem_erase,mem_filter]
    simp only [mem_univ,true_and,marked]
    constructor
    · rintro ⟨p,i,m⟩
      refine ⟨?_,p⟩
      intro q
      rw [q] at m
      contradiction
    rintro ⟨a,b⟩
    obtain ⟨i,l⟩ := Function.ne_iff.mp a
    exact ⟨b,i,by simpa using l⟩
  rw [e,card_erase_of_mem (by simp),price_of_words]

theorem extra_price (t : ℕ) :
    capacity t + (univ.filter (fun x : Word (t+1) => marked x)).card = 2^(t+1) := by
  rw [mixed_count,capacity,pow_succ]
  have z : 0<(2:ℕ)^t := by positivity
  omega

end Negative

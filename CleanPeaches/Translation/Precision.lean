module

public import CleanPeaches.Translation.Permits
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Exact answers from imperfect observations.

A possible event records a state and the report the receiver actually got.
The instrument can allow several reports per state. A receipt encoder on
events sees that report. A tag fixed before measurement is a separate case.
-/
@[expose] public section
noncomputable section
open scoped Classical

namespace CleanPeaches.Precision
open CorpusReceipt

variable {X Y Z A : Type*} (allows : X → Y → Prop) (ask : X → Z)

abbrev Event (allows : X → Y → Prop) := {e : X × Y // allows e.1 e.2}

def shown {allows : X → Y → Prop} (e : Event allows) : Y := e.val.2

def answer {allows : X → Y → Prop} (ask : X → Z) (e : Event allows) : Z := ask e.val.1

def possible (y : Y) : Set Z := {z | ∃ x, allows x y ∧ ask x = z}

def readable : Prop :=
  Decodes (shown (allows := allows)) (answer ask) (fun _ ↦ ())

/-- A certificate is required only at reports the instrument can produce. -/
theorem readable_iff : readable allows ask ↔
    ∀ x x' y, allows x y → allows x' y → ask x = ask x' := by
  rw [readable, decodes_iff]
  constructor
  · exact fun h x x' y left right ↦ h ⟨(x,y),left⟩ ⟨(x',y),right⟩ rfl rfl
  · rintro h ⟨⟨x,y⟩,left⟩ ⟨⟨x',y'⟩,right⟩ same _
    change y = y' at same
    subst y'
    exact h x x' y left right

theorem one_answer {y : Y} (reach : ∃ x, allows x y) :
    (∃ z, possible allows ask y = {z}) ↔
      ∀ x x', allows x y → allows x' y → ask x = ask x' := by
  constructor
  · rintro ⟨z,eq⟩ x x' h h'
    have get (v : X) (ok : allows v y) : ask v = z := by
      apply Set.mem_singleton_iff.mp
      rw [← eq]
      exact ⟨v,ok,rfl⟩
    exact (get _ h).trans (get _ h').symm
  · obtain ⟨x,h⟩ := reach
    intro same
    refine ⟨ask x,Set.ext fun z ↦ ?_⟩
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact same u x hu h
    · rintro rfl
      exact ⟨x,h,rfl⟩

theorem widen {other : X → Y → Prop} (incl : ∀ x y, allows x y → other x y) (y : Y) :
    possible allows ask y ⊆ possible other ask y := by
  rintro _ ⟨x,h,rfl⟩
  exact ⟨x,incl x y h,rfl⟩

/-- For arbitrary state and report types, each report may reuse the alphabet. -/
theorem labels_iff :
    (∃ tag : Event allows → A, Decodes shown (answer ask) tag) ↔
    ∀ y, Nonempty (↥(possible allows ask y) ↪ A) := by
  constructor
  · rintro ⟨tag,works⟩ y
    have h := (decodes_iff ..).mp works
    have witness (z : ↥(possible allows ask y)) : ∃ x, allows x y ∧ ask x = z.val := z.property
    choose x ok eq using witness
    let e (z) : Event allows := ⟨(x z,y),ok z⟩
    refine ⟨⟨fun z ↦ tag (e z),fun z w same ↦ Subtype.ext ?_⟩⟩
    exact (eq z).symm.trans ((h (e z) (e w) rfl same).trans (eq w))
  · intro h
    let code (y) := Classical.choice (h y)
    let tag (e : Event allows) : A :=
      code e.val.2 ⟨ask e.val.1,e.val.1,e.property,rfl⟩
    refine ⟨tag,(decodes_iff ..).mpr ?_⟩
    rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨u,v⟩,hu⟩ equal same
    change y = v at equal
    subst v
    exact congrArg Subtype.val ((code y).injective same)

/-- A finite answer type suffices. The states and readings may both be infinite. -/
theorem bits_iff [Finite Z] (b : ℕ) :
    (∃ tag : Event allows → Fin (2^b), Decodes shown (answer ask) tag) ↔
      ∀ y, Nat.clog 2 (possible allows ask y).ncard ≤ b := by
  rw [labels_iff]
  apply forall_congr'
  intro y
  let _ := Fintype.ofFinite ↥(possible allows ask y)
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨e⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  · intro h
    exact Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using h)

/-- Only one delivered reading is in scope. If it is unreachable this is
a vacuous coding result. Check reachability for claims about the answer. -/
theorem local_bits [Finite Z] (y : Y) (b : ℕ) :
    (∃ tag : Event (fun x z ↦ z = y ∧ allows x z) → Fin (2^b),
      Decodes shown (answer ask) tag) ↔ Nat.clog 2 (possible allows ask y).ncard ≤ b := by
  rw [bits_iff]
  have here : possible (fun x z ↦ z = y ∧ allows x z) ask y = possible allows ask y := by
    ext; simp [possible]
  constructor
  · intro all
    rw [← here]
    exact all y
  · intro h z
    by_cases eq : z = y
    · rwa [eq,here]
    have empty : possible (fun x u ↦ u = y ∧ allows x u) ask z = ∅ := by
      ext; simp [possible,eq]
    simp [empty]

/-- A tag attached to the state before observation must separate every
pair with a shared report and different answers. -/
theorem fixed_tag_iff (tag : X → A) :
    Decodes (shown (allows := allows)) (answer ask) (fun e ↦ tag e.val.1) ↔
    ∀ x x' y, allows x y → allows x' y → tag x = tag x' → ask x = ask x' := by
  rw [decodes_iff]
  constructor
  · exact fun h x x' y a b ↦ h ⟨(x,y),a⟩ ⟨(x',y),b⟩ rfl
  · rintro h ⟨⟨x,y⟩,a⟩ ⟨⟨u,v⟩,b⟩ equal same
    change y = v at equal
    subst v
    exact h x u y a b same

def within (f : X → ℝ) (ε : ℝ) (x : X) (y : ℝ) := |f x - y| ≤ ε

/-- Closed real error intervals touch at equality. The midpoint witnesses the collision. -/
theorem overlap_iff (f : X → ℝ) (ε : ℝ) (x u : X) :
    (∃ y, within f ε x y ∧ within f ε u y) ↔ |f x - f u| ≤ 2*ε := by
  simp only [within,abs_sub_le_iff]
  constructor
  · rintro ⟨_,⟨a,b⟩,c,d⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    exact ⟨(f x+f u)/2,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem separation (f : X → ℝ) (ε : ℝ) :
    readable (within f ε) ask ↔
    ∀ x u, ask x ≠ ask u → 2*ε < |f x - f u| := by
  rw [readable_iff]
  constructor
  · intro h x u ne
    apply lt_of_not_ge
    intro near
    obtain ⟨y,a,b⟩ := (overlap_iff f ε x u).mpr near
    exact ne (h x u y a b)
  · intro h x u y a b
    by_contra ne
    exact (h x u ne).not_ge ((overlap_iff f ε x u).mp ⟨y,a,b⟩)

end CleanPeaches.Precision
end

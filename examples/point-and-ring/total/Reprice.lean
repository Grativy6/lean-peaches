import AllowanceBit

/-! If the receiver chooses the cap later, a different question can
need the turn split. Here the old cap, total and decision bit survive. -/
namespace RingLab.Allowance
open CleanPeaches.CorpusReceipt

def transfer (old target b : ℕ) :=
  ∀ p d p' d', bill p d = b → bill p' d' = b →
    extra old p d = extra old p' d' → fits target p d = fits target p' d'

theorem retarget (old target b : ℕ) :
    transfer old target b ↔ old = target ∨ exceptional target b = false := by
  constructor
  · intro sent
    by_cases e : old = target
    · exact Or.inl e
    right
    by_contra! no
    have yes : exceptional target b = true := by simpa using no
    have notold : exceptional old b = false := by
      have size := (Bool.and_eq_true _ _).mp yes
      have gap : old+1 ≠ boundary b 0 := by
        have eq := of_decide_eq_true size.1
        omega
      simp [exceptional,gap]
    obtain ⟨p,d,p',d',a,c,ne⟩ := (iff_needed target b).mp yes
    apply ne
    exact sent p d p' d' a c (by simp only [extra,a,c,notold,Bool.false_and])
  rintro (e|same) p d p' d' h k bits
  · rw [←e,←read_exact,←read_exact old p' d',bits,h,k]
  have x := no_addition (p:=p) (d:=d) (n:=target) (by rw [h,same])
  have y := no_addition (p:=p') (d:=d') (n:=target) (by rw [k,same])
  rw [←x,←y,h,k]

/-- Payment if a receiving participant can ask for any cap later. -/
def keep (p d : ℕ) := carry (bill p d) d

theorem for_later (p d n : ℕ) :
    read n (bill p d) (exceptional n (bill p d) && keep p d) = fits n p d :=
  read_exact n p d

theorem all_later : Decodes (fun u : ℕ × ℕ => bill u.1 u.2)
    (fun u => fun n : ℕ => fits n u.1 u.2) (fun u => keep u.1 u.2) := by
  refine ⟨fun data n => read n data.val.1 (exceptional n data.val.1 && data.val.2),?_⟩
  exact fun u => funext (for_later u.1 u.2)

theorem switch_back : ¬ transfer 317 318 137 ∧ transfer 318 317 137 ∧
    ¬ transfer 319 318 137 ∧ transfer 318 319 137 := by
  rw [retarget,retarget,retarget,retarget]
  decide +kernel

theorem same_packet :
    answer ⟨317,19,59⟩ = true ∧ answer ⟨317,17,60⟩ = true ∧
    view ⟨317,19,59⟩ = view ⟨317,17,60⟩ ∧
    bit ⟨317,19,59⟩ = bit ⟨317,17,60⟩ ∧
    keep 19 59 = false ∧ keep 17 60 = true := by decide +kernel

end RingLab.Allowance

import SameFees

/- Keep the read fee and the battery left over as separate observables.
   The four balances follow from the actual motion recurrence in Payout. -/
noncomputable section
namespace Battery
open Five Skip Tracks Payout ProbeTree ExamplePrice Drain

def base := budget normal
def a := 4*unitPrice*speed^2
def b := 4*unitPrice*speed
def amount (flag : Bool) (v : ℝ) : ℝ := if flag then v else 0

theorem law (m : Mask) :
    budget m = base + amount m.no15 a + amount m.no16 b := by
  rcases m with ⟨x,y⟩
  cases x <;> cases y <;>
    norm_num [base,a,b,amount,budget,normal,Reset.credits,moves,off,mode,Travel.plan,
      speed,Cross.splitRate,Tubes.rate,Tubes.S,unitPrice,mc2,Rhythm.lo]

theorem prices :
    0.00238694 < a ∧ a < 0.00238695 ∧
    0.00238835 < b ∧ b < 0.00238836 ∧
    0.0000014109 < b-a ∧ b-a < 0.0000014110 := by
  norm_num [a,b,speed,Cross.splitRate,Tubes.rate,Tubes.S,unitPrice,mc2,Rhythm.lo]

theorem positive : 0 < a ∧ a < b := by
  obtain ⟨l,_,_,_,u,_⟩ := prices
  exact ⟨by linarith,by linarith⟩

theorem smallest (m : Mask) : base ≤ budget m := by
  rw [law]
  rcases m with ⟨i,j⟩
  cases i <;> cases j <;> simp only [amount,ite_true,Bool.false_eq_true,ite_false] <;>
    linarith [positive.1,positive.2]

theorem not_zero {m : Mask} (h : m ≠ normal) : base+a ≤ budget m := by
  rw [law]
  rcases m with ⟨i,j⟩
  cases i <;> cases j <;> simp [normal,amount] at h ⊢ <;>
    linarith [positive.1,positive.2]

theorem injective : Function.Injective budget := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  rw [law,law] at h
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [amount] at h ⊢ <;> linarith [positive.1,positive.2]

/-- Read two bits from exact pre-read credit. This treats the credit
    itself as observed. It does not use the level meter to measure it. -/
def recover (E : ℝ) : Mask :=
  if E < base+a/2 then normal
  else if E < base+(a+b)/2 then only15
  else if E < base+b+a/2 then only16 else Skip.both

theorem recover_exact (m : Mask) : recover (budget m) = m := by
  have l := positive.1
  have u := positive.2
  rw [law,recover]
  rcases m with ⟨i,j⟩
  cases i <;> cases j <;> simp only [amount,Bool.false_eq_true,ite_false,ite_true] <;>
    split_ifs <;> first | rfl | exfalso;linarith

def cashRecord (m : Mask) (fee : ℝ) := (fee,budget m-fee)

theorem full_receipt (m : Mask) (fee : ℝ) :
    recover ((cashRecord m fee).1 + (cashRecord m fee).2) = m := by
  simp only [cashRecord,add_sub_cancel]
  exact recover_exact m

theorem cannot_mask {i j : Mask} {f g : ℝ} (same : cashRecord i f = cashRecord j g) :
    i = j := by
  have h := full_receipt i f
  rw [same,full_receipt] at h
  exact h.symm

/-- No convenient postprocessing of the public label can change the
    fee-plus-balance identity. -/
theorem through_reader {α : Type} (t : ProbeTree.Tree α) (m : Mask) (j : Bool)
    {s z : ℕ → ℝ} (hs : Travel.permitted s) (hz : Reflow.errors 500 z) :
    let f := fees t (endLevel m j s z)
    recover (f + (Payout.funds Payout.one m j s z - f)) = m := by
  rw [wallet m j hs hz]
  exact full_receipt m _

def hidesSkipped {α : Type} (out : Mask → α) :=
  ∀ i j, i ≠ normal → j ≠ normal → out i = out j

theorem off15 : only15 ≠ normal := by simp [only15,normal]
theorem off16 : only16 ≠ normal := by simp [only16,normal]
theorem offBoth : Skip.both ≠ normal := by simp [Skip.both,normal]

theorem price_and_change (f : Mask → ℝ) :
    ¬ (hidesSkipped f ∧ hidesSkipped (fun m => budget m-f m)) := by
  rintro ⟨p,q⟩
  have eq : cashRecord only15 (f only15) = cashRecord only16 (f only16) :=
    Prod.ext (p _ _ off15 off16) (q _ _ off15 off16)
  have k := cannot_mask eq
  simp [only15,only16] at k

end Battery

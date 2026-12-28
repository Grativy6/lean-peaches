import Divider
namespace OneStep
open RunNames Retired CompleteTable Keep Roof QuietLine

abbrev Tag := Nat → Nat
def allTag (f : Tag → Prop) := ∀ a, f a
def someTag (f : Tag → Prop) := ∃ a, f a
def someGate (f : (Frame → Nat → Prop) → Prop) := ∃ g, f g
def middle (k : Nat) := if k=15 then 1 else 0

def Reads : Tag → Prop :=
fun tag => someGate (fun g => allFrame (fun r => allFrame (fun t =>
  implies (Thirty r t)
    (iffP (g (joinRows r t) (tag (size r))) (BothSafe r t)))))

def Separates : Tag → Prop :=
fun tag => allN (fun k => implies (leN k (times two fifteen))
  (implies (eqN (tag k) (tag fifteen)) (eqN k fifteen)))

def FitsIn : Nat → Tag → Prop :=
fun bits tag => allN (fun k => implies (leN k (times two fifteen))
  (ltN (tag k) (power bits)))

def SealLaw : Prop :=
allTag (fun tag => iffP (Reads tag) (Separates tag))

def HalfLaw : Prop :=
both (FitsIn one middle) (Reads middle)

def BitLaw : Prop :=
allN (fun n => iffP (someTag (fun tag => both (FitsIn n tag) (Reads tag))) (leN one n))

theorem recover_middle (r t : Frame) (h : r.length=15) :
    (r ++ t).take 15 = r ∧ (r ++ t).drop 15 = t := by
  rw [← h]
  exact ⟨List.take_left, List.drop_left⟩

theorem seal_law : SealLaw := by
  intro tag
  constructor
  · rintro ⟨g,read⟩ k bound key
    let stream := tray ++ tray
    let r := stream.take k
    let t := stream.drop k
    have e : joinRows r t = joinRows tray tray := List.take_append_drop _ _
    have length : size r = k :=
      (List.length_take).trans (Nat.min_eq_left (show k ≤ stream.length from bound))
    have total : Thirty r t := by unfold Thirty; rw [e];rfl
    apply Eq.trans (Eq.symm length)
    apply (cut_law r t e).mp
    apply (read r t total).mp
    change tag k = tag 15 at key
    rw [e,length,key]
    exact (read tray tray rfl).mpr two_safe
  · intro separates
    refine ⟨fun rows mark => mark=tag 15 ∧ BothSafe (rows.take 15) (rows.drop 15),?_⟩
    intro r t len
    have same (h : size r = 15) : BothSafe (List.take 15 (joinRows r t))
        (List.drop 15 (joinRows r t)) ↔ BothSafe r t := by
      unfold joinRows
      rw [(recover_middle r t h).1,(recover_middle r t h).2]
    constructor
    · rintro ⟨key,works⟩
      have bound : size r ≤ 30 := by
        change (r++t).length=30 at len
        rw [List.length_append] at len
        unfold size;omega
      exact (same (separates _ bound key)).mp works
    · intro works
      have h : size r = 15 := ((divider_law _ _ len).mp works).1.1
      exact ⟨congrArg tag h,(same h).mpr works⟩

theorem half_law : HalfLaw := by
  constructor
  · intro k _
    change (if k=15 then 1 else 0) < 2
    split <;> decide
  · apply (seal_law middle).mpr
    intro k _ e
    change (if k=15 then 1 else 0) = 1 at e
    split at e
    · assumption
    · contradiction

theorem bit_law : BitLaw := by
  intro n
  constructor
  · rintro ⟨tag,fits,ok⟩
    cases n with
    | zero =>
      have u : tag 0 < 1 := fits 0 (Nat.zero_le _)
      have v : tag 15 < 1 := fits 15 (show 15 ≤ 30 by decide)
      have impossible : 0 = 15 := (seal_law tag).mp ok 0 (Nat.zero_le _)
        (show tag 0 = tag 15 by omega)
      contradiction
    | succ k => exact Nat.zero_lt_succ k
  · intro e
    exact ⟨middle,(fun k bound => Nat.lt_of_lt_of_le (half_law.1 k bound)
      (Nat.pow_le_pow_right (show 0<2 by decide) e)),half_law.2⟩

end OneStep

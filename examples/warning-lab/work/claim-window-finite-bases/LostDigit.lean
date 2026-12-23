import Switch
namespace Window.Menu
open Window.K Window.Warning Window.Growing

def small : Lens := ⟨18,19,18,by decide,by decide,by decide,by decide,by decide,by decide⟩
def middle : Lens := ⟨22,29,28,by decide,by decide,by decide,by decide,by decide,by decide⟩
def far : Lens := ⟨26,37,36,by decide,by decide,by decide,by decide,by decide,by decide⟩

set_option exponentiation.threshold 1600
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem small_table :
    (∀ r : Fin 18, small.gives r.val r.val ∧
      (r.val≠10 → Nat.Coprime (small.site r.val).B 19)) ∧
    (∀ z : Fin 19, small.gives 10 z.val → z.val=10) ∧
    19∣(small.site 10).B ∧ (18:ℤ)*(2*(small.site 10).C) ≡ 1 [ZMOD 19] := by
  decide +kernel

theorem small_gate (b : ℕ) :
    ways (small.site 10).a 18 ≡ 2^b [MOD 19^2] ↔ b%342=10 :=
  small.repeat_check 342 (by decide +kernel) 10 10 (by decide +kernel) (by decide) b

theorem middle_table :
    (∀ r : Fin 28, (∃ z : Fin 29, middle.gives r.val z.val) ↔ r.val≤22) ∧
    (∀ r : Fin 23, r.val∉([1,4,6,13] : List ℕ) →
        middle.gives r.val r.val ∧ Nat.Coprime (middle.site r.val).B 29) ∧
    (∀ i∈([1,4,6,13] : List ℕ), (∀ z : Fin 29, middle.gives i z.val → z.val=i) ∧
        29∣(middle.site i).B) := by decide +kernel

theorem switches :
    (25:ℤ)*(2*(middle.site 1).C) ≡ 1 [ZMOD 29] ∧
    (6:ℤ)*(2*(middle.site 4).C) ≡ 1 [ZMOD 29] ∧
    (7:ℤ)*(2*(middle.site 13).C) ≡ 1 [ZMOD 29] ∧
    29∣(middle.site 6).C ∧ (19:ℤ)*(((middle.site 6).B/29:ℕ):ℤ) ≡ 1 [ZMOD 29] := by
  decide +kernel

theorem middle_gate {r : ℕ} (h : r∈([1,4,6,13] : List ℕ)) (b : ℕ) :
    ways (middle.site r).a 22 ≡ 2^b [MOD 29^2] ↔ b%812=r := by
  have t : ∀ i∈([1,4,6,13] : List ℕ), ∀ j : Fin 812,
      (along (29+i) 22).2 ≡ 2^j.val [MOD 29^2] ↔ j.val=i := by decide +kernel
  exact middle.repeat_check 812 (by decide +kernel) r r (t r h) (by decide) b

theorem far_table :
    (∀ z : Fin 37, far.gives 17 z.val → z.val=17) ∧
    37∣(far.site 17).B ∧ 37∣(far.site 17).C ∧
    (21:ℤ)*(((far.site 17).B/37:ℕ):ℤ) ≡ 1 [ZMOD 37] := by decide +kernel

theorem far_gate (b : ℕ) :
    ways (far.site 17).a 26 ≡ 2^b [MOD 37^2] ↔ b%1332=17 :=
  far.repeat_check 1332 (by decide +kernel) 17 17 (by decide +kernel) (by decide) b

end Window.Menu

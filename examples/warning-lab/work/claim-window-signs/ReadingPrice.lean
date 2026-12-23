import OneEnding
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

open Window.Warning.Lift

abbrev Seat := Fin 16
def word (s : Seat) : ℕ :=
  [104,102,534,307,523,921,293,204,146,614,841,819,932,409,208,204][s.val]?.getD 0

theorem spells : ∀ s : Seat, bright s=word s := by decide +kernel

theorem ties : ∀ i j : Seat, word i=word j ↔ i=j ∨ (i=7 ∧ j=15) ∨ (i=15 ∧ j=7) := by
  decide +kernel

def Visible (r : ℕ) (s : Seat) := word s=shadow r

theorem missing (h : 16<n) (o : b%2=1) (e : ways n 16=2^b) :
    Visible (n%6435) (branch 4 n) := by
  rw [Visible,←spells]
  exact ten h o e

theorem extra (r : ℕ) (x y : Seat) (a : Visible r x) (b : Visible r y) :
    x.val/8=y.val/8 ↔ x=y := by
  constructor
  · have eq := (ties x y).mp (a.trans b.symm)
    rcases eq with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fun _ => h
    all_goals decide
  rintro rfl
  rfl

theorem ties_possible : Visible 7 7 ∧ Visible 7 15 := by unfold Visible;decide +kernel

theorem sharp (m : ℕ) :
    (∃ save : Seat → Fin m, ∀ r x y, Visible r x → Visible r y →
      save x=save y → x=y) ↔ 2≤m := by
  constructor
  · rintro ⟨save,F⟩
    by_contra! small
    have eq : save 7=save 15 := Fin.ext (by have := (save 7).isLt;have := (save 15).isLt;omega)
    exact (by decide : (7:Seat)≠15) (F _ _ _ ties_possible.1 ties_possible.2 eq)
  intro big
  exact ⟨fun i => ⟨i.val/8,by omega⟩,fun r x y a b eq => (extra r x y a b).mp
    (congrArg Fin.val eq)⟩

theorem identifies_odd {x y p q : ℕ} (lx : 16<x) (ly : 16<y)
    (op : p%2=1) (oq : q%2=1)
    (a : ways x 16=2^p) (b : ways y 16=2^q)
    (same : x%6435=y%6435) (privateBit : x%16/8=y%16/8) : x=y := by
  have ax := missing lx op a
  rw [same] at ax
  have eq := (extra _ _ _ ax (missing ly oq b)).mp privateBit
  have late {t u : ℕ} (o : u%2=1) (e : ways t 16=2^u) : t≠33 := by
    intro bad
    rw [bad,show ways 33 16=2^32 from (odd_half 16).1] at e
    have h := (Nat.pow_right_injective (by decide : 1<2)) e
    omega
  exact Window.Slots.low_four _ _ ((power_iff ..).mpr ⟨lx,p,a⟩)
    ((power_iff ..).mpr ⟨ly,q,b⟩) (late op a) (late oq b) (congrArg Fin.val eq)

def keeps (mask : ℕ) :=
  ∀ x y : Seat, word x &&& mask = word y &&& mask → word x=word y
instance (mask : ℕ) : Decidable (keeps mask) := by unfold keeps;infer_instance

def bill (mask : ℕ) := ∑ i∈range 10, mask / 2^i % 2

theorem five : keeps 964 ∧ bill 964=5 := by decide +kernel

end Window.Signs

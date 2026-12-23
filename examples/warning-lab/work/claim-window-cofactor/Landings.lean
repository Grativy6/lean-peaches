import Ordinary
import OneEnding
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

def Tracks (n a : ℕ) :=
  16<n ∧ ∃ p e : ℕ, p.Prime ∧ 0<e ∧ ways n 16=2^(a*p^e)

def Later (n : ℕ) := n≠33 ∧ ∃ a, 1≤a ∧ a≤3 ∧ Tracks n a

def Located (n a : ℕ) :=
  n ≡ a [MOD 120] ∧ n%4=a ∧ n%3=a%3 ∧
  (a=1 → n%16=1 ∧ n%6435=1) ∧
  (a=2 → (n%16=2 ∨ n%16=10) ∧ n%6435=2) ∧
  (a=3 → n%16=3 ∧ (n%6435=3 ∨ n%6435=6033))

theorem Tracks.paid (h : Tracks n a) : Extra n 16 := by
  obtain ⟨lo,p,e,_,_,eq⟩ := h
  exact (power_iff ..).mpr ⟨lo,_,eq⟩

theorem Tracks.ordinary (n a : ℕ) :
    Tracks n a ↔ 16<n ∧ ∃ p e : ℕ, p.Prime ∧ 0<e ∧
    (∑ i∈range 17,n.choose i)=2^(a*p^e) := by
  rw [Tracks,Window.Center.standard_count]

theorem one (n : ℕ) : Tracks n 1 ↔ Window.Signs.PowerHit n := by
  simp only [Tracks,Window.Signs.PowerHit,one_mul]

theorem regular_test (ha : a=2 ∨ a=3) (hp : p.Prime) (lo : 16<n) (late : n≠33)
    (eq : ways n 16=2^(a*p^e)) :
    16<p ∧ n ≡ a [MOD p] ∧ Allowed a (n%16) (n%6435) := by
  obtain ⟨hi,s⟩ := regular ha hp lo late eq
  have small : 0<2^a-1 ∧ 2^a-1<p := by rcases ha with rfl|rfl <;> omega
  have safe : ¬p∣2^a-1 := fun v => small.2.not_ge (Nat.le_of_dvd small.1 v)
  exact ⟨hi,s.low.congr hp safe,learn hp hi lo late safe s eq⟩

theorem locate (pa : 1≤a) (sa : a≤3) (late : n≠33) (h : Tracks n a) : Located n a := by
  by_cases unit : a=1
  · subst a
    have w := Window.Signs.ending ((one _).mp h) late
    unfold Located Nat.ModEq
    omega
  obtain ⟨lo,p,e,hp,_,eq⟩ := h
  have small : a=2 ∨ a=3 := by omega
  have read := (regular_test small hp lo late eq).2.2
  obtain ⟨first,bit,_,two,three⟩ := to_120 pa (by omega) read
  unfold Located
  have last : a=3 → n%16=a%16 := fun v => bit (Or.inl (by omega))
  unfold Nat.ModEq at first ⊢
  omega

theorem combine (hp : p.Prime) (hi : 16<p) (a : ℕ)
    (u : n ≡ a [MOD p]) (v : n ≡ a [MOD m]) (small : m∣720720^64) :
    n ≡ a [MOD m*p] := by
  have ok := (Window.Signs.not_small hp hi).of_dvd_right small
  exact (Nat.modEq_and_modEq_iff_modEq_mul ok.symm).mp ⟨v,u⟩

theorem twice (hp : p.Prime) (lo : 16<n) (late : n≠33) (eq : ways n 16=2^(2*p^e)) :
    16<p ∧ (n%16=2 ∨ n%16=10) ∧ n ≡ 2 [MOD 51480*p] := by
  obtain ⟨hi,first,allowed⟩ := regular_test (Or.inl rfl) hp lo late eq
  obtain ⟨r,_,_,two,_⟩ := to_120 (by decide) (by decide) allowed
  have h := two rfl
  have mod8 := r.of_dvd (by decide : 8∣120)
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 6435)).mp
    ⟨mod8,show n ≡ 2 [MOD 6435] from h⟩
  refine ⟨hi,?_,combine hp hi _ first both (by decide +kernel)⟩
  clear * - mod8
  unfold Nat.ModEq at mod8
  omega

theorem triple (hp : p.Prime) (lo : 16<n) (late : n≠33) (eq : ways n 16=2^(3*p^e)) :
    16<p ∧ n%16=3 ∧ (n%6435=3 ∨ n%6435=6033) ∧ n ≡ 3 [MOD 720*p] := by
  obtain ⟨hi,first,allowed⟩ := regular_test (Or.inr rfl) hp lo late eq
  obtain ⟨_,last,mod45,_,three⟩ := to_120 (by decide) (by decide) allowed
  have bit : n%16=3 := last (by decide)
  have h := three rfl
  have full := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 45)).mp
    ⟨show n ≡ 3 [MOD 16] from bit,show n ≡ 3 [MOD 45] from mod45⟩
  exact ⟨hi,bit,h,combine hp hi _ first full (by decide +kernel)⟩

theorem Later.paid (h : Later n) : Extra n 16 := by
  obtain ⟨_,_,_,_,f⟩ := h
  exact f.paid

theorem Later.endings (h : Later n) :
    n%16=1 ∨ n%16=2 ∨ n%16=3 ∨ n%16=10 := by
  obtain ⟨late,a,pa,le,u⟩ := h
  have r := locate pa le late u
  obtain ⟨_,_,_,one,two,three⟩ := r
  rcases (by omega : a=1 ∨ a=2 ∨ a=3) with e|e|e
  · exact Or.inl (one e).1
  · rcases (two e).1 with v|v
    · exact Or.inr (Or.inl v)
    exact Or.inr (Or.inr (Or.inr v))
  exact Or.inr (Or.inr (Or.inl (three e).1))

theorem label (pa : 1≤a) (sa : a≤3) (late : n≠33) (h : Tracks n a) :
    n%4=a ∧ (n%3=0 → a=3) ∧ (n%3≠0 → a=n%3) := by
  have u := locate pa sa late h
  have r := u.2.1
  have s := u.2.2.1
  clear * - r s pa sa
  omega

end Window.Cofactor

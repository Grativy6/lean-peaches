import LocalDigits
import Mathlib.NumberTheory.Padics.RingHoms
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {i j n b a e x y : ℕ} {F : R[X]} {d : ℕ → ℕ}

theorem mod_two (z : R) :
    (2:R)∣z ↔ PadicInt.toZModPow 1 z=0 := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,
      pow_one,Nat.cast_ofNat]

theorem both_odd {x y : R} (p : ¬(2:R)∣x) (q : ¬(2:R)∣y) :
    (2:R)∣x-y := by
  rw [mod_two] at p q ⊢
  rw [map_sub,sub_eq_zero]
  generalize PadicInt.toZModPow 1 x = r at *
  generalize PadicInt.toZModPow 1 y = t at *
  have h : ∀ a b : ZMod (2^1), a≠0 → b≠0 → a=b := by decide
  exact h _ _ p q

theorem digit_choice {x y : R} (h : (2:R)^b∣x) (a : (2:R)^b∣y-x)
    (ne : ¬(2:R)^(b+1)∣y-x) :
    (2:R)^(b+1) ∣ y ↔ ¬(2:R)^(b+1) ∣ x := by
  refine ⟨fun hv hu => ne (dvd_sub hv hu),?_⟩
  intro miss
  by_contra fail
  have hy : (2:R)^b∣y := by simpa using dvd_add a h
  obtain ⟨u,U⟩ := h
  obtain ⟨v,V⟩ := hy
  rw [U,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ two_ne)] at miss
  rw [V,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ two_ne)] at fail
  apply ne
  rw [V,U,pow_succ,←mul_sub]
  exact mul_dvd_mul_left _ (both_odd fail miss)

structure Record (F : R[X]) (s : Finset ℕ) (d : ℕ → ℕ) : Prop where
  mono : F.Monic
  deg : F.natDegree=s.card
  pay : Funded F s d
  sep : Separated s d

theorem Record.precision (h : Record F s d) (hi : i∈s)
    (a : x≡i [MOD 2^(d i)]) (c : y≡i [MOD 2^(d i)]) (b : ℕ) :
    (2:R)^(rent s i+b) ∣ F.eval (x:R)-F.eval (y:R) ↔ x≡y [MOD 2^b] := by
  rw [same_precision h.mono h.deg h.pay h.sep hi
    (inside (h.sep _ hi) a) (inside (h.sep _ hi) c),cast_same]

theorem Record.step (h : Record F s d) (hi : i∈s)
    (a : x≡i [MOD 2^(d i)]) (low : d i≤b) (good : Passes F (rent s i+b) x) :
    Passes F (rent s i+(b+1)) (x+2^b) ↔ ¬Passes F (rent s i+(b+1)) x := by
  have split := first_new x b
  have after := (split.1.symm.of_dvd (Nat.pow_dvd_pow 2 low)).trans a
  have g := (h.precision hi after a b).mpr split.1.symm
  have ne := (h.precision hi after a (b+1)).not.mpr
    (show ¬ x+2^b≡x [MOD 2^(b+1)] from fun u => split.2 u.symm)
  rw [←add_assoc] at ne
  rw [←add_assoc,Passes,Passes]
  exact digit_choice good g ne

/- A mathematical representative. Specializations can test the underlying count directly. -/
open Classical in
def walk (F : R[X]) (s : Finset ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => i%2^(d i)
  | j+1 =>
    let x := walk F s d i j
    if Passes F (rent s i+(d i+j+1)) x then x else x+2^(d i+j)

theorem Record.walk_ok (h : Record F s d) (hi : i∈s) (j : ℕ) :
    let n := walk F s d i j
    n≡i [MOD 2^(d i)] ∧ Passes F (rent s i+(d i+j)) n ∧ n<2^(d i+j) := by
  induction j with
  | zero =>
    dsimp only
    rw [walk,add_zero]
    have m : i%2^(d i)≡i [MOD 2^(d i)] := Nat.mod_mod _ _
    refine ⟨m,?_,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    have p := (h.precision hi m (Nat.ModEq.refl _) (d i)).mpr m
    simpa [Passes] using dvd_add p (h.pay _ hi)
  | succ j ih =>
    dsimp only at *
    obtain ⟨v,g,small⟩ := ih
    rw [walk,←add_assoc (d i),pow_succ]
    dsimp only
    split
    · next live => exact ⟨v,live,by omega⟩
    · next no =>
      have a := ((first_new (walk F s d i j) (d i+j)).1.symm.of_dvd
        (Nat.pow_dvd_pow 2 (Nat.le_add_right _ _))).trans v
      exact ⟨a,(h.step hi v (Nat.le_add_right _ _) g).mpr no,by omega⟩

end Window.Addresses

import Collection
namespace Window.Rung
open Window.K Window.Warning Window.Census Window.Samples
open Window.Cover (End Slice First atlas)

def label (k b y : ℕ) (s : Seed) : End :=
  (k.log2+s.a+(b-s.v),
    s.r+step k s*reverseDigits k k.log2 s.a s.r s.v y (b-s.v))

theorem modulus (k b y : ℕ) (s : Seed) :
    (2:ℕ)^(label k b y s).1 = step k s*2^(b-s.v) := by
  rw [label]
  dsimp only
  rw [pow_add]
  rfl

theorem short {k b y : ℕ} {s : Seed} (h : Live k s) :
    (label k b y s).2 < 2^(label k b y s).1 := by
  rw [modulus]
  let t := reverseDigits k k.log2 s.a s.r s.v y (b-s.v)
  have lt : t < 2^(b-s.v) := reverse_lt _ _ _ _ _ _ _
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (step k s) lt)
  change s.r+step k s*t < step k s*(t+1)
  rw [Nat.mul_succ,Nat.add_comm s.r]
  exact Nat.add_lt_add_left h.small _

theorem main_label {k b y n : ℕ} {s : Seed} (h : Live k s)
    (fit : Window.Cover.Fits (label k b y s) n) : Fits k s n := by
  have p : n ≡ (label k b y s).2 [MOD 2^(label k b y s).1] :=
    Eq.trans fit (Nat.mod_eq_of_lt (short h)).symm
  rw [modulus] at p
  exact (p.of_dvd (dvd_mul_right _ _)).trans (Nat.add_mul_mod_self_left _ _ _)

theorem label_iff {k b y n : ℕ} {s : Seed} (hk : 0<k) (h : Live k s)
    (le : s.v≤b) (low : 2^s.v ∣ y) :
    Window.Cover.Fits (label k b y s) n ↔ Fits k s n ∧ Slice k b y n := by
  suffices ∀ f : Fits k s n, Window.Cover.Fits (label k b y s) n ↔ Slice k b y n from
    ⟨fun a => ⟨main_label h a,(this (main_label h a)).mp a⟩,fun ⟨f,a⟩ => (this f).mpr a⟩
  intro f
  obtain ⟨t,ht⟩ := index_of h f
  let q := step k s
  let w := 2^(b-s.v)
  have qp : 0 < q := Nat.two_pow_pos _
  have rem : n % (q*w) = s.r+q*(t%w) := by
    have small : s.r+q*(t%w) < q*w := by
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (show t%w+1 ≤ w from
        Nat.mod_lt _ (Nat.two_pow_pos _)))
      rw [Nat.mul_succ,Nat.add_comm s.r]
      exact Nat.add_lt_add_left h.small _
    have e : n = s.r+q*(t%w)+(q*w)*(t/w) := by
      rw [Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add,Nat.mod_add_div]
      exact ht
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  have ans := h.smooth.read_iff (Window.Binary.top _ hk).2 y (b-s.v) t
  have same := (Nat.modEq_zero_iff_dvd.mpr h.zero).trans (Nat.modEq_zero_iff_dvd.mpr low).symm
  rw [Nat.add_sub_of_le le,and_iff_right same] at ans
  have u := show reading k k.log2 s.a s.r t = ways n k by rw [ht];rfl
  rw [u] at ans
  unfold Window.Cover.Fits
  rw [modulus,rem]
  change s.r+q*(t%w)=s.r+q*_ ↔ _
  rw [add_right_inj,mul_right_inj' qp.ne']
  exact ans.symm.trans ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

-- One extra output digit beyond the initial precision is enough
-- to make each of these endings individually indispensable.
theorem indispensable {k b y : ℕ} {s : Seed} (hk : 0<k) (h : Live k s)
    (lt : s.v<b) (low : 2^s.v ∣ y) :
    First (Slice k b y) (label k b y s) := by
  let x := label k b y s
  have small : x.2 < 2^x.1 := short h
  have fit : Window.Cover.Fits x x.2 := Nat.mod_eq_of_lt small
  have ok := (label_iff hk h lt.le low).mp fit
  have d : k.log2+s.a < x.1 := by unfold x label;dsimp;omega
  refine ⟨small,?_,?_⟩
  · intro n e
    have t : Window.Cover.Fits x n := Eq.trans e.symm fit
    exact ((label_iff hk h lt.le low).mp t).2
  intro a ha forced
  let p := x.1-1
  have e : x.2 ≡ x.2+2^p [MOD 2^p] := (Nat.add_mod_right _ _).symm
  have alt := forced (x.2+2^p) (e.of_dvd (Nat.pow_dvd_pow _ (by change a<x.1 at ha;unfold p;omega)))
  have keep : Fits k s (x.2+2^p) := by
    exact (e.symm.of_dvd (Nat.pow_dvd_pow _ (show k.log2+s.a ≤ p by unfold p;omega))).trans ok.1
  have same := (label_iff hk h lt.le low).mpr ⟨keep,alt⟩
  have u : x.2+2^p ≡ x.2+0 [MOD 2^x.1] := Eq.trans same (Eq.symm fit)
  have bad := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ u)
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp bad
  unfold p at this
  omega

end Window.Rung

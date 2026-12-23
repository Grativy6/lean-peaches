import FixedPackets

noncomputable section
namespace Stripes.Fixed
open Finset

variable {p : Cubic} {l x w J : ℤ} {b i S W m : ℕ}

def height (p : Cubic) (w : ℤ) :=
  |p.b| * (|p.a|+|p.b| * w^2)+|cross p| * w

theorem bounded_height (pos : 0<l) (nonneg : 0≤x) (le : x ≤ w*l)
    (form : value p l x=l^2*J) : |J| ≤ height p w := by
  have up : |p.a+p.b*x^2| ≤ (|p.a|+|p.b| * w^2)*l^2 := by
    calc
      _ ≤ |p.a|+|p.b*x^2| := abs_add_le _ _
      _ = |p.a|+|p.b| * x^2 := by rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
      _ ≤ |p.a| * l^2+|p.b| * (w*l)^2 := by
        apply add_le_add
        · exact le_mul_of_one_le_right (abs_nonneg _) (by have : 1 ≤ l := pos;nlinarith)
        · gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (show 0<l^2 by positivity)
  calc
    _ = |value p l x| := by rw [form,abs_mul,abs_of_nonneg (sq_nonneg l),mul_comm]
    _ ≤ |p.b*linear p x|+|cross p*l*x| := abs_add_le _ _
    _ = |p.b| * |p.a+p.b*x^2|+|cross p| * l*x := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos pos,abs_of_nonneg nonneg];rfl
    _ ≤ |p.b| * ((|p.a|+|p.b| * w^2)*l^2)+|cross p| * l*(w*l) := by gcongr
    _ = height p w*l^2 := by unfold height;ring

theorem finite_max {α : Type*} {s : Finset α} {P : α → ℕ → Prop}
    (each : ∀ a ∈ s, ∃ N, ∀ m ≥ N, P a m) :
    ∃ N, ∀ m ≥ N, ∀ a ∈ s, P a m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s absent ih =>
    obtain ⟨B,one⟩ := each a (mem_insert_self _ _)
    obtain ⟨C,rest⟩ := ih (fun _ mem => each _ (mem_insert_of_mem mem))
    refine ⟨max B C,?_⟩
    intro m large x mem
    rcases mem_insert.mp mem with rfl|inS
    · exact one m (by omega)
    exact rest m (by omega) x inS

def shape (p : Cubic) (i W : ℕ) (J : ℤ) (q : Source b i S m) :=
  On q (p.a*p.b*(2^i:ℤ)^2*W) (p.b^2*(W:ℤ)^2) (cross p*2^i*W) (-J*(2^i:ℤ)^2)

theorem conic_eq (q : Source b i S m) (first : (q.z:ℤ)=2^i*l*x)
    (next : (q.Y:ℤ)=W*l^2) (eq : value p l x=l^2*J) :
    shape p i W J q := by
  rw [shape,On,first,next]
  unfold value linear at eq
  linear_combination (2^i:ℤ)^2*W^2*l^2*eq

theorem bounded_shapes (index : b < i) (size : S ≤ 2^i)
    (nonzero : 0<W) (first : 0<p.a) (second : p.b≠0) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ J, |J| ≤ height p W → ∀ q : Source b i S m, ¬shape p i W J q := by
  let T := Icc (-(height p W)) (height p W)
  have each (J : ℤ) (_ : J ∈ T) :
      ∃ N : ℕ, ∀ m ≥ N, ∀ q : Source b i S m, ¬shape p i W J q := by
    exact one_conic index size (A:=p.a*p.b*(2^i:ℤ)^2*W) (B:=p.b^2*(W:ℤ)^2)
      (by positivity) (by positivity) (cross p*2^i*W) (-J*(2^i:ℤ)^2)
  obtain ⟨N,all⟩ := finite_max each
  exact ⟨N,fun m large J h => all m large J (mem_Icc.mpr (abs_le.mp h))⟩

theorem bounded_packet (index : b < i) (small : S ≤ 2^i)
    (live : 0<W) (zero : p.const=0) (one : p.linear=0) (first : 0<p.a) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ (q : Source b i S m) (x l : ℤ),
      0 ≤ x → (p.a.natAbs:ℤ) < l → x ≤ W*l →
      (q.z:ℤ)=2^i*l*x → (q.Y:ℤ)=W*l^2 → ¬ l^4 ∣ p.val l x := by
  by_cases gone : p.b=0
  · refine ⟨0,?_⟩
    intro m _ q x l _ low _ _ _ cost
    have step := reduce_cost zero one (by omega) cost
    have div := dvd_trans (dvd_pow (dvd_refl l) (by decide : 2≠0)) step
    rw [dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right l x) _),linear,gone,zero_mul,add_zero] at div
    have := Int.le_of_dvd first div
    omega
  obtain ⟨N,avoid⟩ := bounded_shapes index small live first gone
  refine ⟨N,?_⟩
  intro m large q x l nonneg low up atZ atY cost
  obtain ⟨J,eq⟩ := exact_quotient (reduce_cost zero one (by omega) cost)
  have cap := bounded_height (by omega) nonneg up eq
  exact avoid m large J cap q (conic_eq q atZ atY eq)

end Stripes.Fixed

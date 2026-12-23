import LostPrime
noncomputable section
namespace Window.Hundred
open Window.K Window.Warning Window.Exponents Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

def Eligible (a : ℕ) := 17≤a ∧ a≤100 ∧ a≠32

def Priced (a t : ℕ) := Observed 16 ceiling (a*t)

theorem piece (ha : Eligible a) : a∣ceiling := by
  rw [←is_lcm]
  exact Finset.dvd_lcm (s:=Icc 1 100) (f:=id) (b:=a)
    (mem_Icc.mpr ⟨le_trans (by decide) ha.1,ha.2.1⟩)

theorem priced_iff (ha : Eligible a) : Priced a t ↔ ceiling/a ∣ t := by
  obtain ⟨pos,small,off⟩ := ha
  have pa : 0<a := by omega
  have mod := Nat.mul_div_cancel' (piece ⟨pos,small,off⟩)
  rw [←Nat.mul_dvd_mul_iff_left pa,mod]
  constructor
  · intro h
    have r := proved _ h
    have keep := (Nat.dvd_mod_iff (piece ⟨pos,small,off⟩)).mpr (dvd_mul_right a t)
    rcases r with low|high
    · apply Nat.dvd_of_mod_eq_zero
      by_contra bad
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero bad) keep;omega
    rw [high] at keep
    obtain ⟨z,e⟩ := keep
    rcases (by omega : z=0 ∨ z=1 ∨ 2≤z) with rfl|rfl|big
    · omega
    · omega
    have := Nat.mul_le_mul pos big;omega
  intro yes
  exact visible (by rw [Nat.mod_eq_zero_of_dvd yes]; exact Or.inl (by decide))

theorem quotient (ha : Eligible a) : 0<ceiling/a ∧ Priced a (ceiling/a) := by
  refine ⟨Nat.pos_of_ne_zero (fun z => ?_), (priced_iff ha).mpr (dvd_refl _)⟩
  have e := Nat.mul_div_cancel' (piece ha)
  rw [z,mul_zero] at e
  exact (by decide : (0:ℕ) ≠ ceiling) e

theorem unavoidable (ha : Eligible a) (pt : 0<t) (pass : Priced a t) :
    (ceiling/a).primeFactors ⊆ t.primeFactors :=
  Nat.primeFactors_mono ((priced_iff ha).mp pass) pt.ne'

theorem twenty_five : (Nat.primesLE 100).card=25 := by decide +kernel

theorem must_keep (ha : Eligible a) (pt : 0<t) (pass : Priced a t) :
    24≤t.primeFactors.card := by
  have bound := (priced_iff ha).mp pass
  have all : Nat.lcmUpto 100∣a*t :=
    is_lcm.symm ▸ (show ceiling∣a*t by
      have f := Nat.mul_dvd_mul (dvd_refl a) bound
      rwa [Nat.mul_div_cancel' (piece ha)] at f)
  have left := left_over (by have := ha.1;omega) ha.2.1 pt all
  rw [twenty_five] at left;omega

theorem exact_one_missing (ha : Eligible a) (hp : p.Prime) :
    p ∉ (ceiling/a).primeFactors ↔ highest 100 p ∣ a := by
  have bound := (piece ha)
  have positive := (quotient ha).1
  have top := hp.pow_dvd_iff_le_factorization (Nat.pos_of_dvd_of_pos bound
    (by decide : 0<ceiling)).ne' (k:=Nat.log p 100)
  rw [highest,top]
  have h : (ceiling/a).factorization p = Nat.log p 100 - a.factorization p := by
    rw [Nat.factorization_div bound,Finsupp.tsub_apply,←is_lcm,Nat.factorization_lcmUpto _ hp]
  rw [Nat.mem_primeFactors]
  have z := Nat.factorization_eq_zero_iff (ceiling/a) p
  simp only [hp,positive.ne',not_true_eq_false,or_false,false_or] at z
  rw [and_iff_right hp,and_iff_left positive.ne',←z,h,Nat.sub_eq_zero_iff_le]

theorem seen_baseline (ha : Eligible a) :
    (ceiling/a).primeFactors =
      (Nat.primesLE 100).filter (fun p => ¬highest 100 p∣a) := by
  have sub := Nat.primeFactors_mono (Nat.div_dvd_of_dvd (piece ha)) (by decide : ceiling≠0)
  have base : ceiling.primeFactors=Nat.primesLE 100 := by
    rw [←is_lcm,Nat.primeFactors_lcmUpto]
  rw [base] at sub
  ext p
  rw [mem_filter]
  by_cases mem : p∈Nat.primesLE 100
  · obtain ⟨_,hp⟩ := Nat.mem_primesLE.mp mem
    simp only [mem,true_and,←exact_one_missing ha hp,not_not]
  exact iff_of_false (mt (@sub p) mem) (fun v => mem v.1)

theorem at_seventeen :
    ceiling / 17 = 4101198542924263362619635819724253150400 ∧
    Priced 17 (ceiling/17) ∧ (ceiling/17).primeFactors.card=24 := by
  have paid : Eligible 17 := by unfold Eligible;decide
  refine ⟨by decide +kernel,(quotient paid).2,?_⟩
  rw [seen_baseline paid]
  decide +kernel

theorem complete_band (ha : Eligible a) (pt : 0<t)
    (h : (∑ j∈range 17,n.choose j)=2^(a*t)) :
    ceiling/a∣t ∧ 24≤t.primeFactors.card := by
  have eq : ways n 16=2^(a*t) := (Window.Center.standard_count n 16).trans h
  have pass : Priced a t := observed eq _
  exact ⟨(priced_iff ha).mp pass,must_keep ha pt pass⟩

theorem no_prime (ha : Eligible a) (hp : p.Prime) (n e : ℕ) :
    (∑ j∈range 17,n.choose j)≠2^(a*p^e) := by
  intro h
  have small := (complete_band ha (pow_pos hp.pos _) h).2
  by_cases z : e=0
  · rw [z,pow_zero,Nat.primeFactors_one,card_empty] at small;omega
  rw [Nat.primeFactors_prime_pow z hp,card_singleton] at small;omega

end Window.Hundred

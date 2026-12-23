import LargeFactor
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

variable {a t q R : ℕ}

theorem totient_multiple (a t : ℕ) :
    (a*t).totient ≤ t*a.totient := by
  have cover (u : ℕ) : ((range (a*u)).filter a.Coprime).card=u*a.totient := by
    induction u with
    | zero => simp
    | succ u ih =>
      have e : range (a*(u+1)) = range (a*u) ∪ Ico (a*u) (a*u+a) := by
        ext j
        simp only [mem_range,mem_union,mem_Ico,Nat.mul_succ];omega
      have dis : Disjoint ((range (a*u)).filter a.Coprime)
          ((Ico (a*u) (a*u+a)).filter a.Coprime) :=
        disjoint_left.mpr fun _ hl hr =>
          (mem_range.mp (mem_filter.mp hl).1).not_ge (mem_Ico.mp (mem_filter.mp hr).1).1
      rw [e,filter_union,card_union_of_disjoint dis,ih,
        Nat.filter_coprime_Ico_eq_totient,Nat.succ_mul]
  rw [Nat.totient_eq_card_coprime,←cover]
  apply card_le_card
  intro i hi
  obtain ⟨r,c⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨r,c.of_dvd_left (dvd_mul_right a t)⟩

theorem get_slice (h : t∣q) : q.totient ≤ t*(q/t).totient := by
  have a := totient_multiple (q/t) t
  rwa [Nat.div_mul_cancel h] at a

theorem block_fee (q u : ℕ) (inc : ∀ d, 1≤d → d≤2^(u+1) → d∣q) :
    q.totient ≤ 2*∑ d∈Ico (2^u) (2^(u+1)), (q/d).totient := by
  have n := Nat.two_pow_pos u
  apply Nat.le_of_mul_le_mul_left _ n
  calc
    2^u*q.totient = ∑ _d∈Ico (2^u) (2^(u+1)), q.totient := by
      rw [sum_const,Nat.card_Ico,pow_succ,show 2^u*2-2^u=2^u by omega,smul_eq_mul]
    _ ≤ ∑ d∈Ico (2^u) (2^(u+1)), 2^(u+1)*(q/d).totient := by
      apply sum_le_sum
      intro d hd
      obtain ⟨l,r⟩ := mem_Ico.mp hd
      exact (get_slice (inc _ (n.trans_le l) r.le)).trans (Nat.mul_le_mul_right _ r.le)
    _ = _ := by rw [←mul_sum,pow_succ,mul_assoc]

theorem before_power (q u : ℕ) (inc : ∀ d, 1≤d → d≤2^u → d∣q) :
    u*q.totient ≤ 2*∑ d∈Ico 1 (2^u), (q/d).totient := by
  induction u with
  | zero => simp
  | succ u ih =>
    have big : (2:ℕ)^u≤2^(u+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have low := ih (fun d pos le => inc _ pos (le.trans big))
    rw [Nat.succ_mul,←sum_Ico_consecutive _ (Nat.two_pow_pos u) big,mul_add]
    exact Nat.add_le_add low (block_fee q u inc)

/-- One explicit option. Any modulus satisfying the same density estimate works. -/
def wheel (R : ℕ) := ((2:ℕ)^(2*R)).factorial

theorem wheel_ok (R : ℕ) : 0<wheel R ∧ R*(wheel R).totient≤wheel R := by
  have pos : 0<wheel R := Nat.factorial_pos _
  have inc : ∀ d, 1≤d → d≤2^(2*R) → d∣wheel R :=
    fun _ l r => Nat.dvd_factorial l r
  have sub : Ico 1 (2^(2*R)) ⊆ (wheel R).divisors := by
    intro d hd
    obtain ⟨l,r⟩ := mem_Ico.mp hd
    exact Nat.mem_divisors.mpr ⟨inc _ l r.le,pos.ne'⟩
  have sum := sum_le_sum_of_subset_of_nonneg (f:=fun d => (wheel R/d).totient)
    sub (fun _ _ _ => Nat.zero_le _)
  rw [Nat.sum_div_divisors,Nat.sum_totient] at sum
  have ok := (before_power _ _ inc).trans (Nat.mul_le_mul_left _ sum)
  rw [mul_assoc] at ok
  exact ⟨pos,Nat.le_of_mul_le_mul_left ok (by decide)⟩

theorem sparse {s : Finset ℕ} (unit : 0<q) (thin : R*q.totient≤q)
    (spec : ∀ p∈s, p.Prime ∧ q<p ∧ a≤p ∧ p<a+t) :
    R*s.card ≤ t+q := by
  have sub : s ⊆ (Ico a (a+t)).filter q.Coprime := by
    intro p hp
    obtain ⟨pr,large,l,r⟩ := spec p hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,r⟩,(pr.coprime_iff_not_dvd.mpr
      (fun h => large.not_ge (Nat.le_of_dvd unit h))).symm⟩
  have count := (card_le_card sub).trans (Nat.Ico_filter_coprime_le _ _ unit.ne')
  apply (Nat.mul_le_mul_left R count).trans
  rw [←mul_assoc]
  apply (Nat.mul_le_mul_right _ thin).trans
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

end Window.Beyond

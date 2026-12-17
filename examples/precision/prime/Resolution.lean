import Check27
import CleanPeaches.Translation.Precision

/-! A fixed cutoff has a finite set of readings even over infinitely
many primes. There is no single positive error allowance for all cutoffs. -/
noncomputable section
namespace PrimeResolution
open New Twist27 CleanPeaches.Precision Quiet24 Real Finset
open scoped Classical

variable {q : ℕ} [NeZero q] {β H : ℝ}

abbrev Cases (q : ℕ) [NeZero q] (β H : ℝ) :=
  {P : Parameters // P.q₀ = q ∧ Clear q β H P}

def observe (N : ℕ) (P : Cases q β H) := gap P.val q 1 N

def question (S : Finset ℕ) (P : Cases q β H) := word q S P.val

def allowed (q : ℕ) [NeZero q] (β H : ℝ) (N : ℕ) (S : Finset ℕ) (ε y : ℝ) :=
  possible (within (observe (q:=q) (β:=β) (H:=H) N) ε) (question S) y

theorem exact_reading (N : ℕ) (S : Finset ℕ) (y : ℝ) :
    allowed q β H N S 0 y = answers q β H N S y := by
  ext w
  constructor
  · rintro ⟨⟨P,a,b⟩,h,e⟩
    exact ⟨P,a,b,sub_eq_zero.mp (abs_nonpos_iff.mp h),e⟩
  · rintro ⟨P,a,b,h,e⟩
    exact ⟨⟨P,a,b⟩,show |gap P q 1 N - y| ≤ 0 by rw [h,sub_self,abs_zero],e⟩

theorem low_digit (P : Parameters) (q n : ℕ) : digit P q n < 3 := by
  unfold digit
  split
  · have h : 1 - chiK P.d n ≤ 2 := by exact_mod_cast (one_sub_chiK_mem_Icc P.d n).2
    omega
  · decide

theorem finite_readings (N : ℕ) (hn : 1 < N) :
    (Set.range (observe (q:=q) (β:=β) (H:=H) N)).Finite := by
  let J := ↥(Icc 1 N)
  let code (P : Parameters) : J → Fin 3 := fun i ↦ ⟨digit P q i,low_digit P q i⟩
  let value (v : J → Fin 3) : ℝ :=
    (log N-log 1)/q.totient -
      ∑ i : J, ((v i).val:ℝ)*log (i.val.minFac)*(1/i.val - 1/(N:ℝ))⁺
  refine (Set.finite_range value).subset ?_
  rintro _ ⟨P,rfl⟩
  refine ⟨code P.val,?_⟩
  rw [observe,gap_eq,Nat.cast_one,at_one,sub_zero,expansion _ (by positivity) le_rfl]
  unfold value code J
  simp only [at_digit]
  rw [← sum_coe_sort (Icc 1 N)
    (fun i ↦ (digit P.val q i : ℝ) * log i.minFac * (1/(i:ℝ)-1/N)⁺)]

theorem local_stability (N : ℕ) (hn : 1 < N) (S : Finset ℕ) (y : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ allowed q β H N S ε y = answers q β H N S y := by
  let f := observe (q:=q) (β:=β) (H:=H) N
  have closed := ((finite_readings (q:=q) (β:=β) (H:=H) N hn).sdiff (t:={y})).isClosed
  obtain ⟨δ,positive,away⟩ := Metric.isOpen_iff.mp closed.isOpen_compl
    y (by simp)
  refine ⟨δ/2,by positivity,?_⟩
  rw [← exact_reading]
  apply Set.Subset.antisymm
  · rintro _ ⟨P,distP,rfl⟩
    have e : f P = y := by
      by_contra ne
      have ball : f P ∈ Metric.ball y δ := by
        rw [Metric.mem_ball,Real.dist_eq]
        exact (show |f P-y| ≤ δ/2 from distP).trans_lt (by linarith)
      exact (away ball) ⟨⟨P,rfl⟩,ne⟩
    exact ⟨P,show |f P-y| ≤ 0 by rw [e,sub_self,abs_zero],rfl⟩
  · exact widen _ _ (fun _ _ h ↦ h.trans (by positivity)) _

/-- A singleton at zero error can acquire *every* word at any
prescribed positive error. The cutoff and questions stay fixed within
each example. Only finitely many answers are needed, however many primes. -/
theorem no_uniform_radius (multiple : 18480 ∣ q) (above : 1/2 < β) (H : ℝ) {ε : ℝ} (pos : 0 < ε) (k X : ℕ) :
    ∃ (P : Parameters) (S : Finset ℕ), P.q₀ = q ∧ X < P.d ∧ Clear q β H P ∧ #S = k ∧
      (∀ p ∈ S, P.d^2+1 ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD q]) ∧
      let y := gap P q 1 (P.d^2+1)
      (allowed q β H (P.d^2+1) S 0 y).ncard = 1 ∧
      (allowed q β H (P.d^2+1) S ε y).ncard = 2^k := by
  obtain ⟨P,S,hq,big,box,hj,small,n,eligible,_,unique,_⟩ :=
    fragile multiple above H pos k X
  refine ⟨P,S,hq,big,box,n,eligible,?_⟩
  dsimp only
  rw [exact_reading]
  refine ⟨unique,?_⟩
  have all : allowed q β H (P.d^2+1) S ε (gap P q 1 (P.d^2+1)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    have ok (p : ℕ) (hp : p ∈ S) :=
      And.intro (Nat.le_of_succ_le (eligible p hp).1) (eligible p hp).2
    have w := next_door P hq above H ok
    have mem : v ∈ answers q β H (P.d^2+1) S
        (gap P q 1 (P.d^2+1) + jump P) := w.symm ▸ Set.mem_univ _
    obtain ⟨R,a,b,e,tag⟩ := mem
    exact ⟨⟨R,a,b⟩,show |gap R q 1 (P.d^2+1)-gap P q 1 (P.d^2+1)| ≤ ε by
      rw [e,add_sub_cancel_left,abs_of_pos hj];exact small.le,tag⟩
  rw [all,Set.ncard_univ,Nat.card_eq_fintype_card]
  simp [n]

/-- Bits at one delivered reading. Sending may depend on that report. -/
def enough (q : ℕ) [NeZero q] (β H : ℝ) (N : ℕ) (S : Finset ℕ) (ε y : ℝ) (b : ℕ) : Prop :=
  ∃ tag : Event (fun x z ↦ z = y ∧ within (observe (q:=q) (β:=β) (H:=H) N) ε x z) →
    Fin (2^b), CleanPeaches.CorpusReceipt.Decodes shown (answer (question S)) tag

theorem cost (N : ℕ) (S : Finset ℕ) (ε y : ℝ) (b : ℕ) :
    enough q β H N S ε y b ↔ Nat.clog 2 (allowed q β H N S ε y).ncard ≤ b :=
  local_bits _ _ _ _

/-- Zero extra bits at exact precision. At the chosen tolerance k
extra bits are both necessary and sufficient at this same report. -/
theorem price_change (multiple : 18480 ∣ q) (above : 1/2 < β) (H : ℝ)
    {ε : ℝ} (pos : 0 < ε) (k X : ℕ) :
    ∃ (P : Parameters) (S : Finset ℕ), P.q₀ = q ∧ X < P.d ∧ Clear q β H P ∧ #S = k ∧
      (∀ p ∈ S, P.d^2+1 ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD q]) ∧
      let N := P.d^2+1
      let y := gap P q 1 N
      enough q β H N S 0 y 0 ∧ ∀ b, enough q β H N S ε y b ↔ k ≤ b := by
  obtain ⟨P,S,h,big,box,num,valid,one,all⟩ := no_uniform_radius multiple above H pos k X
  refine ⟨P,S,h,big,box,num,valid,?_,fun b ↦ ?_⟩
  · rw [cost,one,Nat.clog_one_right]
  · rw [cost,all,Nat.clog_pow 2 k (by decide)]

end PrimeResolution
end

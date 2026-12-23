import Branches
noncomputable section
namespace Window.Three
open Window.K Window.Warning Window.Exponents Window.Prefix Finset

open Window.Hundred
set_option exponentiation.threshold 32768
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
variable {k Q m N d j i q a b t r L x y : ℕ}
variable {S : Finset ℕ}

def target (Q a y : ℕ) :=
  ∃ n b, Fits Q 16 n b ∧ b%nextPeriod=a ∧ 2^b%11503=y

theorem history_price :
    target Q extra y ↔
      (y=10441 ∧ Q<11503) ∨ (y=2387 ∧ Q<163) ∨ (y=10178 ∧ Q<1621) := by
  have step (n b : ℕ) (fit : Fits Q 16 n b) (e : b%nextPeriod=extra) :
      canFollow Q (phase b) := ⟨n,b,fit,e,rfl⟩
  have back (i : ℕ) (h : canFollow Q i) (same : y=value card11503 extra i) :
      target Q extra y := by
    obtain ⟨n,b,ok,e,w⟩ := h
    exact ⟨n,b,ok,e,(table_value safe11503 (by decide) e).trans (by rw [w,same])⟩
  constructor
  · rintro ⟨n,b,h,e,rfl⟩
    have eq := table_value safe11503 (by decide) e
    change 2^b%11503=value card11503 extra (phase b) at eq
    rw [eq]
    rcases timeline.mp (step n b h e) with ⟨w,low⟩|⟨w,low⟩|⟨w,low⟩
    · rw [w];exact .inl ⟨by decide +kernel,low⟩
    · rw [w];exact .inr (.inl ⟨by decide +kernel,low⟩)
    rw [w];exact .inr (.inr ⟨by decide +kernel,low⟩)
  rintro (⟨rfl,l⟩|⟨rfl,l⟩|⟨rfl,l⟩)
  · exact back 0 (timeline.mpr (.inl ⟨rfl,l⟩)) (by decide +kernel)
  · exact back 1 (timeline.mpr (.inr (.inl ⟨rfl,l⟩))) (by decide +kernel)
  exact back 2 (timeline.mpr (.inr (.inr ⟨rfl,l⟩))) (by decide +kernel)

theorem only_one_before : target 11502 extra y ↔ y=10441 := by
  rw [history_price];omega

theorem pairs :
    (List.range 3).map (value card1621 twin)=[920,5,696] ∧
    (List.range 3).map (value card11503 twin)=[7395,1543,2565] ∧
    ∀ i∈List.range 3, (see card1621 (travel twin i)=true ↔ i=2) ∧
      (see card11503 (travel twin i)=true ↔ i≠2) := by decide +kernel

/-- These witnesses show that each indicated reading really occurs. -/
theorem each_works :
    (ways 16 16 ≡ 2^(travel twin 2) [MOD 1621]) ∧
    (ways 2874 16 ≡ 2^(travel twin 0) [MOD 11503]) ∧
    (ways 197 16 ≡ 2^(travel twin 1) [MOD 11503]) := by
  have a : ways 16 16 ≡ 2^(travel twin 2 % 1620) [MOD 1621] := by
    rw [saturated 16 16 le_rfl];decide +kernel
  have b : ways 2874 16 ≡ 2^(travel twin 0 % 5751) [MOD 11503] := by
    rw [←show (along 2874 16).2=ways 2874 16 by rw [along_exact]];decide +kernel
  have c : ways 197 16 ≡ 2^(travel twin 1 % 5751) [MOD 11503] := by
    rw [←show (along 197 16).2=ways 197 16 by rw [along_exact]];decide +kernel
  exact ⟨a.trans (shift safe1621.loop _).symm,
    b.trans (shift safe11503.loop _).symm,c.trans (shift safe11503.loop _).symm⟩

def sample : ℕ := 11505874

theorem one_row :
    (ways sample 16 ≡ 2^(travel twin 2) [MOD 1621]) ∧
    (ways sample 16 ≡ 2^(travel twin 0) [MOD 11503]) := by
  have a : sample ≡ 16 [MOD 1621] := by decide +kernel
  have b : sample ≡ 2874 [MOD 11503] := by decide +kernel
  exact ⟨(Window.Inside.row_digit safe1621.prime a safe1621.high).trans each_works.1,
    (Window.Inside.row_digit safe11503.prime b safe11503.high).trans each_works.2.1⟩

theorem no_shared_exponent (hb : b%nextPeriod=twin) (x y : ℕ) :
    ¬(ways x 16 ≡ 2^b [MOD 1621] ∧ ways y 16 ≡ 2^b [MOD 11503]) := by
  rintro ⟨first,second⟩
  have a := must_appear safe1621 (by decide) hb first
  have c := must_appear safe11503 (by decide) hb second
  have r := pairs.2.2 _ (List.mem_range.mpr (phase_bound b))
  exact (r.2.mp c) (r.1.mp a)

theorem switch_exposed :
    (∀ q∈({1621,11503} : Finset ℕ), ∃ b, b%nextPeriod=twin ∧
      ways sample 16 ≡ 2^b [MOD q]) ∧
    ¬∃ n b, b%nextPeriod=twin ∧
      ∀ q∈({1621,11503} : Finset ℕ), ways n 16 ≡ 2^b [MOD q] := by
  constructor
  · intro q h
    rw [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨_,by decide +kernel,one_row.1⟩
    exact ⟨_,by decide +kernel,one_row.2⟩
  rintro ⟨n,b,h,all⟩
  exact no_shared_exponent h n n ⟨all 1621 (by decide),all 11503 (by decide)⟩

end Window.Three

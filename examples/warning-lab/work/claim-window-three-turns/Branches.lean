import Price71
noncomputable section
namespace Window.Three
open Window.K Window.Warning Window.Exponents Window.Prefix Finset

open Window.Hundred
set_option exponentiation.threshold 32768
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
variable {k Q m N d j i q a b t r L x y : ℕ}
variable {S : Finset ℕ}

def canFollow (Q j : ℕ) :=
  ∃ n b, Fits Q 16 n b ∧ b%nextPeriod=extra ∧ phase b=j

theorem monotone_cut (h : canFollow Q j) (le : L≤Q) : canFollow L j := by
  obtain ⟨n,b,p,s,r⟩ := h
  exact ⟨n,b,fits_mono p le,s,r⟩

theorem same_branch (small : j<3) :
    canFollow Q j ↔ Returns Q 16 (nextPeriod*3) (travel extra j) := by
  constructor
  · rintro ⟨n,b,p,w,r⟩
    exact later_copy (by decide) (by decide) ⟨n,b,p,(raw_iff old_free small).mpr ⟨w,r⟩⟩
  intro h
  obtain ⟨n,b,fit,u⟩ := real_label h
  exact ⟨n,b,fit,(raw_iff old_free small).mp u⟩

theorem path_zero : canFollow 11502 0 := by
  obtain ⟨n,b,fit,rem⟩ := real_label unlimited
  have ok := must_appear safe1621 (by decide) rem
    (fit safe1621.prime safe1621.high (by decide))
  have limit : ∀ i∈List.range 3, see card1621 (travel extra i)=true → i=0 :=
    by decide +kernel
  exact ⟨n,b,fit,rem,limit _ (List.mem_range.mpr (phase_bound _)) ok⟩

def witnessB : ℕ := 140972912597561679784368691900211530326370552157177438637712802682921755850354522433916678907666966662852731523008025789393652586670291772985809879600576016

def smallRow (q : ℕ) : ℕ :=
  if q=163 then 90 else
  if q=487 then 35 else
  if q=569 then 4 else
  if q=853 then 4 else
  if q=1279 then 431 else
  if q=1297 then 190 else
  if q=1459 then 254 else
  16

/-- Composite positions in this enumeration can be skipped only with a proper factor. -/
def trial (b Q : ℕ) (pick : ℕ → ℕ) :=
  ∀ q∈List.range (Q+1), q≤16 ∨
    (∃ x∈[2,3,5,7,11,13,17,19,23,29,31,37], 1<x ∧ x<q ∧ x∣q) ∨
    (along (pick q) 16).2%q = 2^(b%(q-1))%q

theorem trial_ok {pick : ℕ → ℕ} (check : trial b Q pick) : feasible Q 16 b := by
  intro q hp lo hi
  rcases check q (List.mem_range.mpr (by omega)) with low|⟨u,_,l,r,dv⟩|e
  · omega
  · rcases (Nat.dvd_prime hp).mp dv with h|h <;> omega
  rw [along_exact] at e
  have v : ways (pick q) 16 ≡ 2^(b%(q-1)) [MOD q] := e
  exact ⟨_,v.trans (shift (fermat hp (by omega)) _).symm⟩

theorem one_table : trial (travel extra 1) 162 (fun _ => 16) := by
  unfold trial;decide +kernel

theorem two_table : trial witnessB 1620 smallRow := by
  unfold trial;decide +kernel

theorem path_one : canFollow 162 1 := by
  obtain ⟨n,ok⟩ := (shared_iff (by decide : 2≤16)).mpr (trial_ok one_table)
  exact ⟨n,_,ok,by decide +kernel,by decide +kernel⟩

theorem path_two : canFollow 1620 2 := by
  obtain ⟨n,ok⟩ := (shared_iff (by decide : 2≤16)).mpr (trial_ok two_table)
  exact ⟨n,_,ok,by decide +kernel,by decide +kernel⟩

theorem first_loss : ¬canFollow 163 1 := by
  rintro ⟨n,b,h,e,w⟩
  have bad := must_appear safe163 (by decide) e
    (h safe163.prime safe163.high (by decide))
  rw [w] at bad
  exact (by decide +kernel : see card163 (travel extra 1) ≠ true) bad

theorem second_loss : ¬canFollow 1621 2 := by
  rintro ⟨n,b,h,e,w⟩
  have bad := must_appear safe1621 (by decide) e
    (h safe1621.prime safe1621.high (by decide))
  rw [w] at bad
  exact (by decide +kernel : see card1621 (travel extra 2) ≠ true) bad

theorem final_loss : ¬canFollow 11503 0 := by
  rintro ⟨n,b,h,e,_⟩
  have out := after_cut h
  rw [e] at out
  exact (by unfold original;decide : ¬original extra) out

theorem timeline : canFollow Q j ↔
    (j=0 ∧ Q<11503) ∨ (j=1 ∧ Q<163) ∨ (j=2 ∧ Q<1621) := by
  constructor
  · intro h
    have lim : j<3 := by obtain ⟨n,b,_,_,rfl⟩ := h;exact phase_bound b
    rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl|rfl|rfl
    · exact .inl ⟨rfl,lt_of_not_ge (fun le => final_loss (monotone_cut h le))⟩
    · exact .inr (.inl ⟨rfl,lt_of_not_ge (fun le => first_loss (monotone_cut h le))⟩)
    exact .inr (.inr ⟨rfl,lt_of_not_ge (fun le => second_loss (monotone_cut h le))⟩)
  rintro (⟨rfl,lo⟩|⟨rfl,lo⟩|⟨rfl,lo⟩)
  · exact monotone_cut path_zero (by omega)
  · exact monotone_cut path_one (by omega)
  exact monotone_cut path_two (by omega)

end Window.Three

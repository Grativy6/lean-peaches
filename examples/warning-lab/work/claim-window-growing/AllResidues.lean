import Packed

namespace Window.Growing
open Window.K

abbrev Moves := List (Code × Code × Code)

def factors : List ℕ → Code
  | [] => [1]
  | r::rs => prod [-(r:ℤ),1] (factors rs)

def sweep (p : ℕ) (F G U V E : Code) : Moves → Code → ℕ → Bool
  | [],w,j =>
    decide (j=p) && passPlan p (.add (.mul (.leaf U) (.leaf F)) (.mul (.leaf V) (.leaf (plus w [0,-1])))) (.leaf G) E
  | (q,r,z)::ms,w,j =>
    passPlan p (.mul (.leaf [0,1]) (.mul (.leaf w) (.leaf w)))
      (.add (.mul (.leaf q) (.leaf F)) (.leaf r)) z && sweep p F G U V E ms r (j+j+1)

def checkList (p k a : ℕ) (rs : List ℕ) (U V E : Code) (ms : Moves) :=
  sweep p (equation k a) (factors rs) U V E ms [1] 0

variable {p k n a : ℕ} {F G U V E w : Code} {j : ℕ} {ms : Moves} {rs : List ℕ}

theorem factor_list [Fact (Nat.Prime p)] (h : readAt (n:ZMod p) (factors rs)=0) :
    ∃ r∈rs, n ≡ r [MOD p] := by
  induction rs with
  | nil => simp [readAt,factors] at h
  | cons r rs ih =>
    rw [factors,read_prod,mul_eq_zero] at h
    rcases h with eq|eq
    · simp only [readAt,Int.cast_neg,Int.cast_natCast,Int.cast_one,mul_zero,add_zero,
        mul_one,neg_add_eq_zero] at eq
      exact ⟨r,List.mem_cons_self,(ZMod.natCast_eq_natCast_iff _ _ _).mp eq.symm⟩
    · obtain ⟨i,t,h⟩ := ih eq
      exact ⟨i,List.mem_cons_of_mem _ t,h⟩

theorem sweep_sound [Fact (Nat.Prime p)] {x : ZMod p}
    (root : readAt x F=0) (yes : sweep p F G U V E ms w j=true)
    (state : readAt x w=x^j) : readAt x G=0 := by
  induction ms generalizing w j with
  | nil =>
    rw [sweep,Bool.and_eq_true,decide_eq_true_eq] at yes
    have h := checked_plan yes.2 x
    simp only [expand] at h
    rw [read_plus,read_prod,read_prod,root,read_plus,state,yes.1,ZMod.pow_card] at h
    simpa [readAt] using h.symm
  | cons qr ms ih =>
    obtain ⟨q,r,z⟩ := qr
    rw [sweep,Bool.and_eq_true] at yes
    apply ih yes.2
    have h := checked_plan yes.1 x
    simp only [expand,read_plus,read_prod,root,state,mul_zero,zero_add] at h
    rw [←h,pow_succ,pow_add]
    simp only [readAt,Int.cast_zero,Int.cast_one,mul_zero,add_zero]
    ring

theorem all_residues [Fact (Nat.Prime p)]
    (ok : checkList p k a rs U V E ms=true) (value : ways n k ≡ a [MOD p]) :
    ∃ r∈rs, n ≡ r [MOD p] :=
  factor_list (sweep_sound (read_equation value) ok (by simp [readAt]))

end Window.Growing

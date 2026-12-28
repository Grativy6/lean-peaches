import JointReader
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

def ExpOnly (m d : ℕ) :=
  ∀ b c, Observed 16 m b → Observed 16 m c → b ≡ c [MOD d] → b%m=c%m

theorem first_exp (good : Tight m) (big : 32<m) (loop : 33∣m) :
    IsLeast {d : ℕ | 0<d ∧ ExpOnly m d} 33 := by
  refine ⟨⟨by decide,?_⟩,?_⟩
  · intro b c u v agree
    exact (read33 loop (good b u)).symm.trans ((show b%33=c%33 from agree).trans (read33 loop (good c v)))
  rintro d ⟨pos,ok⟩
  by_contra! low
  obtain ⟨r,u,t,v,ne,same⟩ := short_exponent ⟨d,low⟩ pos
  have left := in_tags.mp u
  have right := in_tags.mp v
  have eq : r%m=t%m := ok r t (by
    obtain ⟨y,hy⟩ := original_power left
    exact observed hy m) (by obtain ⟨y,hy⟩ := original_power right; exact observed hy m) same
  unfold original at left right
  rw [Nat.mod_eq_of_lt (by omega : r<m), Nat.mod_eq_of_lt (by omega : t<m)] at eq
  exact ne eq

theorem first_pair (good : Tight m) (big : 32<m) (loop : 36∣m) (L : ℕ) :
    IsLeast {d : ℕ | 0<d ∧ Enough m d L} 37 := by
  refine ⟨⟨by decide,pair37 good loop L⟩,?_⟩
  rintro d ⟨pos,ok⟩
  exact le_of_not_gt fun small => too_short big pos small L ok

theorem first_count (good : Tight m) (big : 32<m) (loop : 36∣m) :
    IsLeast {d : ℕ | 0<d ∧ CountOnly m d} 37 := by
  refine ⟨⟨by decide,read37 good loop⟩,?_⟩
  rintro d ⟨pos,ok⟩
  have all : Enough m d 0 := fun _ _ _ _ _ _ _ _ px py _ => ok _ _ _ _ px py
  exact (first_pair good big loop 0).2 ⟨pos,all⟩

theorem first_position (good : Tight m) (big : 32<m) (loop : 36∣m) :
    IsLeast {d : ℕ | 0<d ∧ RowOnly m d} 37 := by
  refine ⟨⟨by decide,position37 good loop⟩,?_⟩
  rintro d ⟨pos,ok⟩
  have all : Enough m d 0 := fun _ _ _ _ _ _ _ _ px py u _ => ok _ _ _ _ px py u
  exact (first_pair good big loop 0).2 ⟨pos,all⟩

def decode (v : ℕ) : Option ℕ := tags.find? (fun i => 2^i%37==v)
def from_row (v : ℕ) := decode ((along v 16).2%37)

theorem works : ∀ u ∈ tags, decode (2^u%37)=some u := by decide +kernel

theorem recover (good : Tight m) (loop : 36∣m) (pass : Matches m n b) :
    decode (ways n 16%37) = some (b%m) ∧ from_row (n%37)=some (b%m) := by
  have cycle : 2^m ≡ 1 [MOD 37] := enlarge loop (by decide)
  have seen := (pass _ (by decide) (by decide) cycle).trans (shift cycle b)
  have used := works _ (in_tags.mpr (good b ⟨n,pass⟩))
  have localRow := row_digit (by decide : Nat.Prime 37)
    (Nat.mod_modEq n 37) (by decide : 16<37)
  rw [from_row,along_exact]
  exact ⟨(congrArg decode (show ways n 16%37=2^(b%m)%37 from seen)).trans used,
    (congrArg decode (show ways (n%37) 16%37=2^(b%m)%37 from localRow.trans seen)).trans used⟩

theorem reading (good : Tight m) (loop : 36∣m) (eq : ways n 16=2^b) :
    from_row (n%37)=some (b%m) := by
  have pass : Matches m n b := fun _ _ _ _ => by rw [eq]
  exact (recover good loop pass).2

theorem seven_again :
    from_row 7=some 7 ∧ from_row 17=some 7 ∧ from_row 18=some 7 ∧
    from_row 33=some 32 ∧ from_row 34=some 32 ∧ from_row 19=none := by
  decide +kernel

end Window.Exponents

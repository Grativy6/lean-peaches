import Smallest
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- Read only the common primes of d and the retained tests. -/
def Separates (m d : ℕ) :=
  ∀ r t, original r → original t → Related m d (2^r) (2^t) → r=t

def LongEnough (m d : ℕ) := ∀ j : ℕ, 0<j → j≤32 → ¬Related m d (2^j) 1

theorem difference (low : r<t) (equal : Related m d (2^r) (2^t)) :
    Related m d (2^(t-r)) 1 := by
  intro q hp hi loop dv
  have cop := (hp.coprime_iff_not_dvd.mpr
    (fun h => (show 2<q by omega).not_ge (Nat.le_of_dvd (by decide : 0<2) h))).pow_right r
  apply Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one
  rw [←pow_add,Nat.add_sub_of_le low.le,mul_one]
  exact (equal _ hp hi loop dv).symm

theorem criterion : Separates m d ↔ LongEnough m d := by
  constructor
  · intro split j pos high eq
    by_cases lower : j≤16
    · have z := split j 0 (Or.inl lower) (Or.inl (by decide)) (by rw [pow_zero];exact eq)
      omega
    have z := split 32 (32-j) (Or.inr rfl) (Or.inl (by omega)) (by
      intro q hp hi loop dv
      have w := (eq q hp hi loop dv).mul_left (2^(32-j))
      rwa [←pow_add,Nat.sub_add_cancel high,mul_one] at w)
    omega
  intro h r t u v e
  have s : r≤32 := by unfold original at u;omega
  have w : t≤32 := by unfold original at v;omega
  rcases lt_trichotomy r t with low|yes|high
  · exact (h _ (by omega : 0<t-r) (by omega) (difference low e)).elim
  · exact yes
  exact (h _ (by omega : 0<r-t) (by omega)
    (difference high (fun q p i l dv => (e q p i l dv).symm))).elim

theorem need_common (big : 32<m) (pos : 0<d) (L : ℕ) (ok : Enough m d L) :
    Separates m d := by
  intro r t u v test
  obtain ⟨x,y,b,c,lx,ly,lb,lc,eb,ec,_,_,px,py,a,e⟩ := collide big pos L u v test
  exact eb.symm.trans ((ok x y b c lx ly lb lc px py a e).trans ec)

theorem same_record (good : Tight m) (h : Separates m d)
    (x : Matches m n b) (y : Matches m j c)
    (agree : Related m d (ways n 16) (ways j 16)) : b%m=c%m := by
  apply h _ _ (good b ⟨n,x⟩) (good c ⟨j,y⟩)
  intro q hp high loop dv
  have left := (x q hp high loop).trans (shift loop b)
  have right := (y q hp high loop).trans (shift loop c)
  exact left.symm.trans ((agree q hp high loop dv).trans right)

theorem full_test (good : Tight m) (big : 32<m) (pos : 0<d) (L : ℕ) :
    (Enough m d L ↔ LongEnough m d) ∧ (RowOnly m d ↔ LongEnough m d) ∧
      (CountOnly m d ↔ LongEnough m d) := by
  have a : Separates m d → RowOnly m d :=
    fun ok _ _ _ _ x y e => same_record good ok x y
      (fun _ hp hi _ dv => row_digit hp (e.of_dvd dv) hi)
  have b : Separates m d → CountOnly m d :=
    fun ok _ _ _ _ x y e => same_record good ok x y (fun _ _ _ _ dv => e.of_dvd dv)
  have c : RowOnly m d → Enough m d L := fun yes _ _ _ _ _ _ _ _ u v e _ => yes _ _ _ _ u v e
  have e : CountOnly m d → Enough m d L := fun yes _ _ _ _ _ _ _ _ u v _ w => yes _ _ _ _ u v w
  simp only [←criterion]
  exact ⟨⟨need_common big pos L,fun h => c (a h)⟩,⟨fun h => need_common big pos L (c h),a⟩,
    ⟨fun h => need_common big pos L (e h),b⟩⟩

theorem blind (big : 32<m) (t L : ℕ) : ¬Enough m (2^t) L := by
  intro ok
  have too := criterion.mp (need_common big (Nat.two_pow_pos _) L ok)
  apply too 1 (by decide) (by decide)
  intro q hp high _ dv
  exact ((show 2<q by omega).not_ge (Nat.le_of_dvd (by decide : 0<2)
    (hp.dvd_of_dvd_pow dv))).elim

end Window.Exponents

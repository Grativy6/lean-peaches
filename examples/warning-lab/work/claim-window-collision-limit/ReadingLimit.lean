import TwentyNineGuard
namespace Window.FixedPair
open Window.PrimeBand Window.Turn Window.Address

def Fits (q : ℕ) (a v : ℤ) (n : ℕ) :=
  atRow count16 n ≡ a [ZMOD (q:ℤ)] ∧ atRow fit16 n ≡ v [ZMOD (q:ℤ)]

def Tied (d : ℕ) (a v : ℤ) :=
  ∃ n m, Fits (17^d) a v n ∧ Fits (17^d) a v m ∧ ¬n ≡ m [MOD 17^d]

def shared (a v : ℤ) := Nat.gcd (bottom a v).natAbs (top a v).natAbs

def recover (a v : ℤ) := ((top a v / bottom a v + 13)/2).toNat
def direct (b : ℕ) := recover (left b) (rightWord b)

variable {q n m d j b : ℕ} {a v : ℤ}

theorem on_row (n : ℕ) :
    recover (atRow count16 n) (atRow fit16 n) = n := by
  have ne : bottom (atRow count16 n) (atRow fit16 n) ≠ 0 :=
    fun h => denominator n (by rw [h];exact dvd_zero _)
  rw [recover,←row_identity,Int.mul_ediv_cancel _ ne,shift]
  omega

theorem actual (hit : Late n 16 b) : direct b=n := by
  rw [direct,←(supplied hit).1,←(supplied hit).2,on_row]

theorem one_candidate (b : ℕ) : (∃ n, Late n 16 b) ↔ Late (direct b) 16 b := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨n,h⟩
  rwa [actual h]

theorem shared_positive (a v : ℤ) : 0 < shared a v := by
  rcases nonzero a v with h|h
  · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h)
  · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h)

theorem Fits.lower (h : Fits q a v n) (dv : j∣q) : Fits j a v n :=
  ⟨h.1.of_dvd (by exact_mod_cast dv),h.2.of_dvd (by exact_mod_cast dv)⟩

theorem Fits.same (x : Fits q a v n) (y : Fits q a v m) : Same q n m :=
  ⟨x.1.trans y.1.symm,x.2.trans y.2.symm⟩

theorem Fits.relate (x : Fits q a v n) :
    shift 16 n*bottom a v ≡ top a v [ZMOD (q:ℤ)] :=
  reading_equation x.1 x.2

theorem chord (x : Fits q a v n) (y : Fits q a v m) :
    q ∣ 2*((m:ℤ)-n).natAbs*(bottom a v).natAbs := by
  have c := Int.modEq_iff_dvd.mp (x.relate.trans y.relate.symm)
  rw [←sub_mul,show shift 16 m-shift 16 n=2*((m:ℤ)-n) by unfold shift;ring,
    Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_mul] at c
  exact c

theorem odd_cancel {p d t z : ℕ} (hp : Nat.Prime p) (nz : ¬p∣t)
    (full : p^d ∣ t*z) : p^d∣z :=
  ((hp.coprime_iff_not_dvd.mpr nz).pow_left _).dvd_of_dvd_mul_left full

theorem obstruction (x : Fits (17^d) a v n) (y : Fits (17^d) a v m)
    (apart : ¬ n ≡ m [MOD 17^d]) :
    17^d ∣ shared a v := by
  have diff : ¬n ≡ m [MOD 17] := fun e =>
    apart (within checks17.1 (by decide) e (x.same y))
  rw [Nat.modEq_iff_dvd,Int.natCast_dvd] at diff
  have clean : ¬17 ∣ 2*((m:ℤ)-n).natAbs :=
    fun h => diff (((by norm_num : Nat.Prime 17).dvd_mul.mp h).resolve_left (by decide))
  have dv := odd_cancel (by norm_num : Nat.Prime 17) clean (chord x y)
  have f : (↑(17^d:ℕ):ℤ) ∣ bottom a v := Int.natCast_dvd.mpr dv
  exact Nat.dvd_gcd dv (Int.natCast_dvd.mp
    (x.relate.dvd_iff.mp (dvd_mul_of_dvd_right f _)))

theorem stops (h : Tied d a v) : 17^d ≤ shared a v := by
  obtain ⟨_,_,x,y,n⟩ := h
  exact Nat.le_of_dvd (shared_positive _ _) (obstruction x y n)

theorem exact29 (d n m : ℕ) :
    Same (29^d) n m ↔ n ≡ m [MOD 29^d] := by
  refine ⟨?_,automatic⟩
  intro pair
  let a := atRow count16 n
  let c := atRow fit16 n
  have h : Fits (29^d) a c n := ⟨Int.ModEq.refl _,Int.ModEq.refl _⟩
  have b : Fits (29^d) a c m := pair.symm
  have no : ¬29∣(bottom a c).natAbs := fun x => denominator n (Int.natCast_dvd.mpr x)
  have up := chord h b
  rw [mul_comm] at up
  have prime : Nat.Prime 29 := by norm_num
  rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
  exact odd_cancel prime (by decide : ¬29∣2) (odd_cancel prime no up)

end Window.FixedPair

import DatePrice
import Spacing

/- The arithmetic is extracted from the record contracts here.
   m = b+1 is the total number of dates retained, *including* last. -/
noncomputable section
namespace Precision
open Align Pattern TwoEnds DatePrice
variable {h n k b D : ℕ} {w : Rates}

def longest (h : ℕ) := h/h.minFac

theorem product (h : ℕ) : h.minFac*longest h=h := Nat.mul_div_cancel' (Nat.minFac_dvd h)

theorem maximum (l : 2≤h) (comp : ¬ Nat.Prime h) :
    2≤longest h ∧ longest h<h ∧ longest h∣h ∧
    ∀ d, 2≤d → d<h → d∣h → d≤longest h := by
  have pos := (Nat.minFac_prime (by omega : h≠1)).two_le
  have lt : h.minFac<h := lt_of_le_of_ne (Nat.minFac_le (by omega))
    (fun e => comp (Nat.prime_def_minFac.mpr ⟨l,e⟩))
  refine ⟨?_,Nat.div_lt_self (by omega) pos,Nat.div_dvd_of_dvd (Nat.minFac_dvd _),?_⟩
  · by_contra! m
    have a := Nat.mul_le_mul_left h.minFac (by omega : longest h≤1)
    rw [product,Nat.mul_one] at a
    omega
  intro d x y s
  obtain ⟨j,e⟩ := s
  have v : 2≤j := by
    by_contra! m
    rcases (show j=0 ∨ j=1 by omega) with a|a <;> simp [a] at e <;> omega
  have u := Nat.minFac_le_of_dvd v (Dvd.intro_left d e.symm)
  exact (Nat.le_div_iff_mul_le (by omega : 0<h.minFac)).mpr
    ((Nat.mul_le_mul_left d u).trans_eq e.symm)

theorem cutoff (l : 2≤h) (comp : ¬ Nat.Prime h) :
    full h k b ↔ (b+2)*longest h≤k := by
  obtain ⟨x,y,u,v⟩ := maximum l comp
  exact ⟨fun p => p _ x y u,fun q d i j a =>
    (Nat.mul_le_mul_left _ (v d i j a)).trans q⟩

theorem exact_start (a : present w (n+1) D) (l : k≤n) :
    feasible n k b w D ↔ Nat.Prime (n+2) ∨ (b+2)*longest (n+2)≤k := by
  rw [sharp a l]
  by_cases g : Nat.Prime (n+2)
  · exact ⟨fun _ => Or.inl g,fun _ d x y s => ((Nat.prime_def_lt'.mp g).2 d x y s).elim⟩
  rw [or_iff_right g,cutoff (by omega) g]

/-- Starting two gaps before the end, a successful hiding design
    exists precisely below the minimum symmetry multiplicity.
    At exactly minFac-1 dates no compatible rearrangement suffices. -/
theorem latest (a : present w (n+1) D) (comp : ¬ Nat.Prime (n+2)) :
    feasible n n b w D ↔ b+2<(n+2).minFac := by
  rw [exact_start a le_rfl,or_iff_right comp]
  let y := longest (n+2)
  have l : 2≤y := (maximum (by omega) comp).1
  have cut : (n+2).minFac*y=n+2 := product (n+2)
  change (b+2)*y≤n ↔ _
  constructor
  · intro g
    exact Nat.lt_of_mul_lt_mul_right (by rw [cut];omega : (b+2)*y<(n+2).minFac*y)
  intro g
  have v := Nat.mul_le_mul_right y g
  rw [Nat.succ_mul,cut] at v
  omega

theorem detects (a : present w (n+1) D) (comp : ¬ Nat.Prime (n+2)) :
    (∀ j, j≤n → ¬feasible n j b w D) ↔ (n+2).minFac ≤ b+2 := by
  constructor
  · intro g
    exact Nat.le_of_not_gt (fun u => g n le_rfl ((latest a comp).mpr u))
  intro g j l f
  have m := (exact_start a l).mp f
  have h := (m.resolve_left comp).trans l
  have z := (latest a comp).mp ((exact_start a le_rfl).mpr (.inr h))
  omega

theorem sevens : (47+2).minFac=7 := by
  have l := (Nat.minFac_prime (by decide : 47+2≠1)).two_le
  have u := Nat.minFac_le_of_dvd (by decide : 2≤7) (by decide : 7∣(47+2))
  have g : ∀ d : Fin 8, 2≤d.val → d.val∣(47+2) → d.val=7 := by decide
  exact g ⟨_,Nat.lt_succ_of_le u⟩ l (Nat.minFac_dvd _)

theorem forty_nine (a : present w 48 D) (l : k≤47) :
    feasible 47 k b w D ↔ (b+2)*7≤k := by
  rw [exact_start a l,or_iff_right (by decide : ¬Nat.Prime (47+2))]
  rw [longest,sevens]

theorem forty_two (a : present w 48 D) :
    feasible 47 42 4 w D ∧ ¬feasible 47 41 4 w D ∧
      ∀ j, j≤47 → ¬feasible 47 j 5 w D := by
  exact ⟨(forty_nine a (by decide)).mpr (by decide),
    fun z => (by decide : ¬(4+2)*7≤41) ((forty_nine a (by decide)).mp z),
    (detects a (by decide)).mpr (by rw [sevens])⟩

end Precision

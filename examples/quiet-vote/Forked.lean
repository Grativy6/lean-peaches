import Endpoints

/- A different way to obtain the same early table. Count at gap t
   instead of t+1. Keep every binary pattern possible, with a strict
   per-pattern advantage for the quiet one over at least one other.
   Minimize the total. The comparison needs no physical inputs. -/
noncomputable section
namespace Forked
open Pattern Flow Settlement Moving Reserve Floor Units TwoEnds Endpoints
variable {w : Rates} {t D : ℕ}

def open_at (w : Rates) (t D : ℕ) :=
  Law w ∧ counted w t D ∧ (∀ i, i≤t → 0<w t i) ∧
    ∃ i, i≤t ∧ w t i < w t 0

theorem minimum (p : open_at w t D) : capacity t ≤ D := by
  obtain ⟨h,d,live,i,l,v⟩ := p
  obtain ⟨j,m⟩ := light_exists w t
  obtain ⟨a,b,u,eq,e⟩ := division h m d
  have z : (0:ℝ)<D := by exact_mod_cast d.1
  have first : 0<a := by
    have q : (0:ℝ)<a := u ▸ mul_pos z (live j m.1)
    exact_mod_cast q
  have hold := quiet_unit h d l v
  have last : 0<b := by
    have forced : forces w t (1/(D:ℝ)) := by
      intro q g H r
      have lower := hold q g H r
      have s : observe q H 0 ≤ FollowUp.held q t H := by
        apply Finset.single_le_sum (f:=observe q H) _ (Finset.mem_range.mpr (by omega))
        intro y member
        have := Finset.mem_range.mp member
        exact mul_nonneg (size_pos y).le (g.1.nonneg _ _ (by omega))
      exact lower.trans s
    have a : 0<excess w t j :=
      lt_of_lt_of_le (by positivity : (0:ℝ)<1/D) ((total_floor h m).mp forced)
    by_contra! fail
    have eb : b=0 := by omega
    rw [e,eb,Nat.cast_zero,zero_div] at a
    exact lt_irrefl _ a
  have v := Nat.mul_le_mul_left (2^t) (show 1≤a from first)
  rw [Nat.mul_one] at v
  unfold capacity
  omega

def continuing (t : ℕ) : Rates := Parking.blend 0 (amount t)

theorem equal_plan (t) : continuing t=Single.plan t 1 0 := by
  simp [continuing,Single.plan,Single.vote,amount,capacity,Single.population]

theorem full (t : ℕ) : positive (continuing t) := by
  rw [equal_plan]
  exact (Single.works t 0 (by decide)).2

theorem attained (p : 0<t) : open_at (continuing t) t (capacity t) := by
  rw [equal_plan,show capacity t=Single.population t 1 by simp [capacity,Single.population]]
  have g := Single.works (k:=1) t 0 (by decide)
  refine ⟨g.1,Single.counted_at t 1 0 (by omega) rfl,
    fun i l => g.2 _ _ l,1,p,?_⟩
  have a := Single.pos t 1
  simp [Single.plan,Parking.blend,stop,size,a]

theorem twins (p : present w t (capacity t)) :
    same w (continuing t) t := by
  refine ⟨by rw [equal_plan];exact (Single.works t 0 (by decide)).1,?_⟩
  exact fun _ l _ q => (snapshot p l q).symm

/-- One compulsory stop and one continuing law agree through the
    observed horizon, then give different chances of a new change. -/
theorem split_next (p : present w t (capacity t)) :
    Neighbors.hit w t=2*Neighbors.hit (continuing t) t ∧
    0<Neighbors.hit (continuing t) t := by
  have q := (twins p).2 t le_rfl 0 (by omega)
  have old := Flow.split p.1 t 0 (by omega)
  rw [(tight p).1,← q] at old
  have e : w (t+1) (t+1)=2*continuing t (t+1) (t+1) := by
    have y := half t
    simp [continuing,Parking.blend,stop,size] at old ⊢
    nlinarith [congrArg (fun x => amount t*x) y]
  have g := full t (t+1) (t+1) le_rfl
  unfold Neighbors.hit observe
  exact ⟨by rw [e];ring, mul_pos (size_pos _) g⟩

theorem forever_floor (p : 0<t) (x : ℝ) :
    forcesAt (continuing t) t 0 x ↔ x≤amount t := by
  rw [equal_plan]
  have e := (Single.first (k:=1) (by decide) p).2.1 x
  simpa [Single.vote,Single.population,amount,capacity] using e

end Forked

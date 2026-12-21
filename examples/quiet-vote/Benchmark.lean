import Relocate
import Comparison

/- Target-bearing comparison, isolated from all clock-only rules.
   The inherited ballot and the one-standard-uncertainty window were
   selected in the previous experiment. -/
noncomputable section
namespace Benchmark
open Pattern Flow Settlement Parking Ballot Reserve Floor Units FollowUp Comparison

/-- The earlier lower bound is already certified by the observed
    ledger. Its location cannot be recovered from the answer alone. -/
theorem all_futures {w} (p : Test) (fit : inside (rate p w 16)) :
    forces w 16 floorShare := by
  intro v g H l
  have eq : rate p v 16=rate p w 16 := by
    unfold rate subtotal
    apply Finset.sum_congr rfl
    intro i u
    rw [g.2 _ le_rfl i (Nat.le_of_lt_succ (Finset.mem_range.mp u))]
  exact necessary g.1 p (by rwa [eq]) H l

theorem old_receipt {w} (h : Law w) (p : Test) (fit : inside (rate p w 16)) :
    ∃ j, j≤16 ∧ w 16 j ≤ 241000211/15794250000000 := by
  obtain ⟨j,l,e⟩ := (total_receipt h _ _).mp (all_futures p fit)
  refine ⟨j,l,?_⟩
  norm_num [floorShare] at e
  linarith

def alternative := blend 2 floorShare

/-- Same fixed test, same answer and every future total the same.
    In the second law the never-changed row fades completely. -/
theorem shift :
    Law alternative ∧ positive alternative ∧ Moving.fades alternative 0 ∧
    inside (rate (by_row pick) alternative 16) ∧
    rate (by_row pick) alternative 16 = rate (by_row pick) tuned 16 ∧
    (∀ H, 16≤H → held alternative 16 H=held tuned 16 H) ∧
    (∀ x, forcesAt alternative 16 0 x ↔ x≤0) := by
  have lo : 0 ≤ floorShare := by norm_num [floorShare]
  have u : floorShare<1 := by norm_num [floorShare]
  have e : rate (by_row pick) alternative 16=rate (by_row pick) tuned 16 :=
    Relocate.identical pick (j:=2) (k:=0) (by decide) (by decide) (by decide) _
  exact ⟨Parking.legal _ lo u.le,fun _ _ p => full _ lo u p,rest _ lo (by decide),
    by rw [e];exact calibrated.2.2,e,fun _ l => Relocate.same_total (by decide) l _,
    Relocate.zero_quiet (by decide) (by decide) lo u.le⟩

theorem paid_quiet (x : ℝ) : forcesAt tuned 16 0 x ↔ x≤floorShare := by
  have lo : 0≤floorShare := by norm_num [floorShare]
  have u : floorShare<1 := by norm_num [floorShare]
  have l : light tuned 16 1 := by
    refine ⟨by decide,?_⟩
    intro r _
    by_cases h : r=0
    · simp [tuned,blend,stop,size,h,lo]
    simp [tuned,blend,stop,h]
  rw [row_floor calibrated.1 l (Nat.zero_le _)]
  simp [tuned,blend,stop,size]

/-- Discrete population needed to attain the exact forced floor. -/
theorem multiple {D j : ℕ} {w} (d : counted w 16 D)
    (e : excess w 16 j=floorShare) (l : j≤16) : 15794250000000 ∣ D := by
  obtain ⟨z,v⟩ := d.2 j l
  have g : w 16 j=241000211/15794250000000 := by
    norm_num [excess,floorShare] at e
    linarith
  rw [g] at v
  have a : D*241000211=15794250000000*z := by
    have b : (D:ℝ)*241000211=15794250000000*(z:ℝ) := by linarith
    exact_mod_cast b
  have prime : Nat.Coprime 15794250000000 241000211 := by decide
  exact prime.dvd_of_dvd_mul_right ⟨z,a⟩

theorem attained (k : ℕ) (p : 0<k) :
    counted tuned 16 (15794250000000*k) := by
  refine ⟨by omega,?_⟩
  intro i _
  by_cases z : i=0
  · refine ⟨301172115*k,?_⟩
    subst i
    norm_num [tuned,blend,floorShare,stop,size,fair]
    ring
  · refine ⟨241000211*k,?_⟩
    norm_num [tuned,blend,floorShare,stop,size,fair,z]
    ring

theorem exact_floor {D : ℕ} (p : 0<D) :
    (∃ w j, Law w ∧ counted w 16 D ∧ light w 16 j ∧
      excess w 16 j=floorShare ∧ inside (rate (by_row pick) w 16)) ↔
    15794250000000 ∣ D := by
  constructor
  · rintro ⟨w,j,_,d,l,e,_⟩
    exact multiple d e l.1
  rintro ⟨k,rfl⟩
  refine ⟨tuned,1,calibrated.1,attained _ (by omega),⟨by decide,?_⟩,?_,calibrated.2.2⟩
  · intro i _
    by_cases e : i=0
    · norm_num [tuned,blend,stop,size,e,floorShare,fair]
    simp [tuned,blend,stop,e]
  norm_num [excess,tuned,blend,stop,floorShare,fair]

end Benchmark

import TwoStarts
import OneLamp

/- An exact observation window. The two opposite positions can be
   separated by just two particular places in a half-turn. -/
namespace LampClock
open Window.K Window.Warning Window.Cover Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def flash (n : ℕ) := ways n 14 % 4096 = 0
def sites : List ℕ := [
  12, 13, 14, 29, 1670, 2061, 2077, 2853, 4109, 4125,
  6153, 6157, 6173, 6949, 8203, 8205, 8206, 8221, 9862, 10248,
  10253, 10269, 11045, 11204, 12301, 12317, 12899, 14349, 14365, 15141,
  16396, 16397, 16398, 16413, 18054, 18445, 18461, 19237, 20493, 20509,
  22537, 22541, 22557, 23333, 24587, 24589, 24590, 24605, 26246, 26637,
  26653, 27429, 27588, 28685, 28701, 29283, 29703, 30733, 30749, 31525]

theorem table : sites.toFinset=rows 14 12 0 := by
  have check : sites.all (fun n => decide (n<32768 ∧ (along n 14).2 % 4096=0))=true := by
    decide +kernel
  apply eq_of_subset_of_card_le
  · intro n h
    have e := of_decide_eq_true ((List.all_eq_true.mp check) n (List.mem_toFinset.mp h))
    rw [along_exact] at e
    exact mem_rows.mpr ⟨e.1,e.2.symm⟩
  · rw [List.toFinset_card_of_nodup (by decide +kernel : sites.Nodup), Window.Census.after_zero]
    decide

theorem known (n : ℕ) : flash n ↔ n%32768 ∈ sites := by
  have e : ways (n%32768) 14 % 4096 = ways n 14 % 4096 := by
    have p := (Window.Warning.Lift.trace_iff 3 14 11 (n%32768) n (by decide) (by decide)).mpr
      (Nat.mod_mod n 32768)
    simpa only [Lift.Trace,Nat.add_zero] using congrFun p 0
  rw [←List.mem_toFinset,table,mem_rows]
  change flash n ↔ n%32768<32768 ∧ 0=ways (n%32768) 14%4096
  rw [e,flash,eq_comm]
  exact (and_iff_right (Nat.mod_lt _ (by decide))).symm

theorem tagged (n : ℕ) (h : flash n) :
    (flash (n+17) ↔ n%16384=12) ∧ (flash (n+3) ↔ n%16384=8203) ∧
    (flash (n+16384) ↔ ¬(n%16384=10248 ∨ n%16384=13319)) := by
  have t : sites.all (fun r => decide (
      ((r+17)%32768 ∈ sites ↔ r%16384=12) ∧
      ((r+3)%32768 ∈ sites ↔ r%16384=8203) ∧
      ((r+16384)%32768 ∈ sites ↔ ¬(r%16384=10248 ∨ r%16384=13319))))=true := by
    decide +kernel
  have e := of_decide_eq_true ((List.all_eq_true.mp t) _ ((known n).mp h))
  rw [known,known,known]
  rw [Nat.mod_add_mod,Nat.mod_add_mod,Nat.mod_add_mod,
      Nat.mod_mod_of_dvd n (by decide : 16384 ∣ 32768)] at e
  exact e

theorem identity {n r : ℕ} (e : n%32768=r%32768) : flash n ↔ flash r := by
  rw [known,known,e]

theorem halves (n : ℕ) :
    n%32768=n%16384 ∨ n%32768=n%16384+16384 := by
  have h := Nat.mod_mod_of_dvd n (by decide : 16384 ∣ 32768)
  let z := n%32768
  change z%16384=n%16384 at h
  have l : z<32768 := Nat.mod_lt _ (by decide)
  change z=n%16384 ∨ z=n%16384+16384
  rw [←h]
  by_cases a : z<16384
  · exact Or.inl (Nat.mod_eq_of_lt a).symm
  · rw [Nat.mod_eq_sub_mod (show 16384 ≤ z by omega),Nat.mod_eq_of_lt (show z-16384<16384 by omega)]
    omega

theorem tag17 (n : ℕ) : flash n ∧ flash (n+17) ↔ n%16384=12 := by
  refine ⟨fun a => (tagged n a.1).1.mp a.2,fun h => ?_⟩
  have on : flash n := by
    rw [known]
    rcases halves n with a|a <;> rw [a,h] <;> decide +kernel
  exact ⟨on,(tagged n on).1.mpr h⟩

theorem tag3 (n : ℕ) : flash n ∧ flash (n+3) ↔ n%16384=8203 := by
  refine ⟨fun a => (tagged n a.1).2.1.mp a.2,fun h => ?_⟩
  have on : flash n := by
    rw [known]
    rcases halves n with a|a <;> rw [a,h] <;> decide +kernel
  exact ⟨on,(tagged n on).2.1.mpr h⟩

theorem turn (n : ℕ) : flash (n+16384+16384) ↔ flash n := by
  rw [Nat.add_assoc,show 16384+16384=32768 by decide]
  exact identity (Nat.add_mod_right _ _)

theorem half (n : ℕ) : (flash n ↔ flash (n+16384)) ↔ ¬(n%16384=10248 ∨ n%16384=13319) := by
  by_cases h : flash n
  · have t := (tagged n h).2.2
    exact ⟨fun e => t.mp (e.mp h),fun a => ⟨fun _ => t.mpr a, fun _ => h⟩⟩
  by_cases w : flash (n+16384)
  · have e := (tagged _ w).2.2
    rw [turn,Nat.add_mod_right] at e
    exact ⟨fun a => e.mp (a.mpr w),fun v => ⟨fun _ => w,fun _ => e.mpr v⟩⟩
  · have off : ¬(n%16384=10248 ∨ n%16384=13319) := by
      intro e
      rw [known] at h w
      rw [←Nat.mod_add_mod n 32768 16384] at w
      rcases halves n with a|a <;> rcases e with b|b <;> rw [a,b] at h w
      · exact h (by decide +kernel)
      · exact w (by decide +kernel)
      · exact w (by decide +kernel)
      · exact h (by decide +kernel)
    exact ⟨fun _ => off,fun _ => ⟨fun a => False.elim (h a),fun b => False.elim (w b)⟩⟩

def sameRead (u v t : ℕ) := ∀ i < t, flash (u+i) ↔ flash (v+i)
def tells (t : ℕ) := ∀ u v, sameRead u v t ↔ u%32768=v%32768

theorem aim (u x : ℕ) (l : u%16384 ≤ x) :
    (u+(x-u%16384))%16384=x%16384 := by
  rw [←Nat.mod_add_mod, Nat.add_sub_of_le l]

theorem half_phase (u v t : ℕ) (w : 13313 ≤ t) (e : sameRead u v t) :
    u%16384=v%16384 := by
  have pair (i d : ℕ) (l : i+d < t) (p : flash (u+i) ∧ flash (u+i+d)) :
      flash (v+i) ∧ flash (v+i+d) :=
    ⟨(e _ (by omega : i<t)).mp p.1,by
      rw [Nat.add_assoc]; exact (e _ l).mp (by rw [←Nat.add_assoc];exact p.2)⟩
  have long (i : ℕ) (l : i+17 < t) (p : (u+i)%16384 = 12) : u%16384=v%16384 := by
    have r := (tag17 (v+i)).mp (pair i 17 l ((tag17 _).mpr p))
    exact Nat.ModEq.add_right_cancel' i (p.trans r.symm)
  have short (i : ℕ) (l : i+3 < t) (p : (u+i)%16384=8203) : u%16384=v%16384 := by
    have r := (tag3 (v+i)).mp (pair i 3 l ((tag3 _).mpr p))
    exact Nat.ModEq.add_right_cancel' i (p.trans r.symm)
  by_cases a : u%16384 ≤ 12
  · exact long (12-u%16384) (by omega) (aim u 12 a)
  by_cases b : u%16384 ≤ 8203
  · exact short (8203-u%16384) (by omega) (aim u 8203 b)
  · exact long (16396-u%16384) (by omega) (aim u 16396 (by omega))

theorem orientation (u v : ℕ) (e : u%16384=v%16384) :
    u%32768=v%32768 ∨ (u+16384)%32768=v%32768 := by
  rcases halves u with l|l <;> rcases halves v with r|r
  · exact Or.inl (l.trans (e.trans r.symm))
  · right
    rw [←Nat.mod_add_mod u 32768 16384,l,e,r,Nat.mod_eq_of_lt (by omega : v%16384+16384<32768)]
  · right
    rw [←Nat.mod_add_mod u 32768 16384,l,e,r,Nat.add_assoc,
      show 16384+16384=32768 by decide,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : v%16384<32768)]
  · exact Or.inl (by rw [l,e,r])

theorem separates (u t : ℕ) (w : 13313 ≤ t) :
    ∃ i < t, (u+i)%16384=10248 ∨ (u+i)%16384=13319 := by
  by_cases a : u%16384≤10248
  · exact ⟨10248-u%16384,by omega,Or.inl (aim u 10248 a)⟩
  by_cases b : u%16384≤13319
  · exact ⟨13319-u%16384,by omega,Or.inr (aim u 13319 b)⟩
  · exact ⟨26632-u%16384,by omega,Or.inl (aim u 26632 (by omega))⟩

theorem complete (u v t : ℕ) (w : 13313≤t) (h : sameRead u v t) : u%32768=v%32768 := by
  rcases orientation u v (half_phase _ _ _ w h) with e|e
  · exact e
  · obtain ⟨i,l,x⟩ := separates u t w
    have eq : (u+i+16384)%32768=(v+i)%32768 := by
      rw [Nat.add_right_comm u i]
      exact Nat.ModEq.add_right i e
    exact False.elim (((half _).mp ((h i l).trans (identity eq).symm)) x)

theorem tie : sameRead 13320 29704 13312 := by
  intro i h
  rw [show 29704+i=13320+i+16384 by omega,half]
  by_cases sm : 13320+i<16384
  · rw [Nat.mod_eq_of_lt sm]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 16384≤13320+i),
      Nat.mod_eq_of_lt (by omega : 13320+i-16384<16384)]
    omega

theorem exact_window (t : ℕ) : tells t ↔ 13313≤t := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro small
    have bad := (h 13320 29704).mp (fun i l => tie i (by omega))
    exact absurd bad (by decide)
  · intro h u v
    exact ⟨complete _ _ _ h,fun eq i _ => identity (Nat.ModEq.add_right i eq)⟩
end LampClock

import LiftBound
namespace Window.Warning.Lift
open Window.K

-- Search for the next row by asking a weaker, precisely stated
-- question. Is its count divisible by the next possible power of two?
def needBits (m start : Nat) := width (along start (2^m)).2

def firstIn (m start bits j : Nat) :=
  start+j + 2^m * inverse m (2^m) (start+j) 0 bits

theorem firstIn_spec (m start bits j : Nat) :
    start+j ≤ firstIn m start bits j ∧
    2^bits ∣ ways (firstIn m start bits j) (2^m) ∧
    firstIn m start bits j < start+j+2^(m+bits) := by
  unfold firstIn
  have d := inverse_range m (2^m) (start+j) 0 bits
  refine ⟨Nat.le_add_right _ _,?_,?_⟩
  · apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.zero_mod (2^bits),dyadic_inverse]
    exact Nat.mod_eq_of_lt d
  · rw [Nat.pow_add]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left d (Nat.two_pow_pos m)) _

theorem firstIn_min (m start bits j t : Nat)
    (div : 2^bits ∣ ways (start+j+2^m*t) (2^m)) :
    firstIn m start bits j ≤ start+j+2^m*t := by
  have e := ((dyadic_inverse m (start+j) bits 0 t).mp
    ((Nat.mod_eq_zero_of_dvd div).trans (Nat.zero_mod _).symm))
  unfold firstIn
  rw [← e]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mod_le _ _)) _

-- A running minimum with one real branch at the base.
def least (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => min (least f n) (f (n+1))

theorem least_spec (f : Nat → Nat) (n : Nat) :
    (∃ j, j ≤ n ∧ least f n = f j) ∧ (∀ j, j ≤ n → least f n ≤ f j) := by
  induction n with
  | zero =>
    refine ⟨⟨0,Nat.le_refl _,rfl⟩,?_⟩
    intro j le
    have e : j=0 := by omega
    rw [e]; exact Nat.le_refl _
  | succ n ih =>
    rw [least]
    constructor
    · obtain ⟨j,hj,h⟩ := ih.1
      rcases Nat.le_total (least f n) (f (n+1)) with l|l
      · exact ⟨j,by omega,(Nat.min_eq_left l).trans h⟩
      · exact ⟨_,Nat.le_refl _,Nat.min_eq_right l⟩
    · intro j h
      by_cases last : j=n+1
      · rw [last];exact Nat.min_le_right _ _
      · exact Nat.le_trans (Nat.min_le_left _ _) (ih.2 j (by omega))

def firstMultiple (m start bits : Nat) := least (firstIn m start bits) (2^m-1)

theorem firstMultiple_spec (m start bits : Nat) :
    start ≤ firstMultiple m start bits ∧
    2^bits ∣ ways (firstMultiple m start bits) (2^m) ∧
    ∀ n, start ≤ n → 2^bits ∣ ways n (2^m) → firstMultiple m start bits ≤ n := by
  have spec := least_spec (firstIn m start bits) (2^m-1)
  obtain ⟨j,_,hit⟩ := spec.1
  have good := firstIn_spec m start bits j
  unfold firstMultiple
  refine ⟨by omega,by rw [hit];exact good.2.1,?_⟩
  intro n lo div
  let r := (n-start)%2^m
  let t := (n-start)/2^m
  have hr : r ≤ 2^m-1 := by have h : r < 2^m := Nat.mod_lt _ (Nat.two_pow_pos _);omega
  have eq : n = start+r+2^m*t := by
    rw [Nat.add_assoc]
    unfold r t
    rw [Nat.mod_add_div]
    omega
  rw [eq] at div ⊢
  exact Nat.le_trans (spec.2 r hr) (firstIn_min _ _ _ _ _ div)

def jump (m start : Nat) := firstMultiple m start (needBits m start)

theorem need_eq (m n : Nat) : needBits m n = width (ways n (2^m)) := by
  rw [needBits,along_exact]

theorem no_skip (m start n : Nat) (lo : start ≤ n) (hit : Extra n (2^m)) :
    jump m start ≤ n := by
  apply (firstMultiple_spec _ _ _).2.2 n lo
  obtain ⟨_,b,h⟩ := (power_iff _ _).mp hit
  have up := ways_mono_runs (2^m) start n lo
  rw [h] at up ⊢
  rw [need_eq]
  exact Nat.pow_dvd_pow _ ((width_iff _ _).mpr up)

theorem jump_iff (m start : Nat) (lo : 2^m < start) :
    jump m start = start ↔ Extra start (2^m) := by
  have e := firstMultiple_spec m start (needBits m start)
  constructor
  · intro h
    have d : 2^(needBits m start) ∣ ways (jump m start) (2^m) := e.2.1
    rw [h,need_eq] at d
    apply (fixed_iff _ _ lo).mp
    exact Nat.le_antisymm (Nat.le_of_dvd (positive _ _) d)
      ((width_iff _ _).mp (Nat.le_refl _))
  · intro h
    exact Nat.le_antisymm (no_skip m _ _ (Nat.le_refl _) h) e.1

-- This is a decision procedure on every finite interval. The theorem
-- makes no assertion that searching for a later hit must terminate.
def orbit (m start : Nat) : Nat → Nat
  | 0 => start
  | t+1 => jump m (orbit m start t)

theorem progress (m start t : Nat) (lo : 2^m < start) :
    start ≤ orbit m start t ∧
    (Extra (orbit m start t) (2^m) ∨ start+t ≤ orbit m start t) := by
  induction t with
  | zero => exact ⟨Nat.le_refl _, Or.inr (Nat.le_refl _)⟩
  | succ t ih =>
    have ge : orbit m start t ≤ jump m (orbit m start t) := (firstMultiple_spec _ _ _).1
    have h := jump_iff m (orbit m start t) (by omega)
    rw [orbit]
    refine ⟨Nat.le_trans ih.1 ge,?_⟩
    by_cases same : jump m (orbit m start t) = orbit m start t
    · rw [same]; exact Or.inl (h.mp same)
    · have p := ih.2.resolve_left (fun x => same (h.mpr x))
      exact Or.inr (by omega)

theorem search_iff (m start last : Nat) (lo : 2^m < start) (le : start ≤ last) :
    (∃ n, start ≤ n ∧ n ≤ last ∧ Extra n (2^m)) ↔
    orbit m start (last-start+1) ≤ last := by
  constructor
  · rintro ⟨n,hn,upper,h⟩
    have all (t : Nat) : orbit m start t ≤ n := by
      induction t with
      | zero => exact hn
      | succ t ih => rw [orbit];exact no_skip m _ _ ih h
    exact Nat.le_trans (all _) upper
  · intro below
    have r := progress m start (last-start+1) lo
    exact ⟨_,r.1,below,r.2.resolve_right (by omega)⟩

end Window.Warning.Lift

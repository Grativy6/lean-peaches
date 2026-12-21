import TwoEnds

/- At minimum capacity all the intermediate rows are empty.
   Because releases from older patterns agree, an empty old row
   prevents any further release. -/
noncomputable section
namespace Endpoints
open Pattern Flow Settlement Moving FollowUp Reserve TwoEnds Finset
variable {t : ℕ} {w : Rates}

def amount (t : ℕ) : ℝ := 1/(capacity t:ℝ)

theorem tight (p : present w t (capacity t)) :
    w (t+1) 0=amount t ∧ held w t (t+1)=amount t := by
  have z : 0 < (capacity t:ℝ) := by unfold capacity;positivity
  obtain ⟨a,b,c⟩ := pay p
  have v : (capacity t:ℝ)=(2:ℝ)^t+1 := by simp [capacity]
  unfold amount
  rw [eq_div_iff z.ne',eq_div_iff z.ne']
  constructor <;> linarith

theorem at_first (p : present w t (capacity t)) {i} (l : i≤t) :
    w (t+1) i = if i=0 then amount t else 0 := by
  by_cases e : i=0
  · subst i
    simpa using (tight p).1
  have h : 0 ∈ range (t+1) := mem_range.mpr (by omega)
  have m : i∈(range (t+1)).erase 0 :=
    mem_erase.mpr ⟨e,mem_range.mpr (by omega)⟩
  have z : ∀ r ∈ range (t+1), 0≤observe w (t+1) r := by
    intro r g
    have := mem_range.mp g
    exact mul_nonneg (size_pos _).le (p.1.nonneg _ _ (by omega))
  have upper := single_le_sum (f:=observe w (t+1))
    (fun j g => z j (mem_of_mem_erase g)) m
  have q : observe w (t+1) 0=amount t := by simpa [observe,size] using (tight p).1
  have g := add_sum_erase (range (t+1)) (observe w (t+1)) h
  have u := (tight p).2
  unfold held at u
  have eq : observe w (t+1) i=0 :=
    le_antisymm (by linarith) (z i (mem_of_mem_erase m))
  rw [ite_eq_right e]
  exact (mul_eq_zero.mp eq).resolve_left (size_pos i).ne'

theorem freeze (h : Law w) {s i} (l : i≤s) (e : w s i=0) {H} (later : s≤H)
    {j} (q : j≤s) : w H j=w s j := by
  have x := invariant h q l later
  have y := decreases h l later
  linarith [h.nonneg H i (l.trans later)]

theorem forever (p : present w t (capacity t)) (l : 0<t)
    {H} (later : t+1≤H) (i : ℕ) (q : i≤t+1) : w H i = w (t+1) i := by
  have e := at_first p (i:=1) l
  rw [ite_eq_right (by decide : (1:ℕ)≠0)] at e
  exact freeze p.1 (by omega) e later q

theorem remains (p : present w t (capacity t)) (l : 0<t)
    {H} (later : t+1≤H) : w H 0=amount t :=
  (forever p l later 0 (by omega)).trans (tight p).1

theorem no_new (p : present w t (capacity t)) (l : 0<t)
    {H} (later : t+1≤H) : w (H+1) (H+1)=0 := by
  have a := Flow.split p.1 H 0 (by omega)
  rw [remains p l later,remains p l (show t+1≤H+1 by omega)] at a
  linarith

theorem rest (p : present w t (capacity t)) {N} (l : N≤t) :
    held w N (t+1)=amount t := by
  unfold held
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simpa [observe,size] using (tight p).1
  intro i m ne
  have u := mem_range.mp m
  rw [observe,at_first p (show i≤t by omega),ite_eq_right ne,mul_zero]

theorem snapshot (p : present w t (capacity t)) {N} (l : N≤t) {r} (q : r≤N) :
    w N r=Parking.blend 0 (amount t) N r := by
  have e := equal_release p.1 (show N≤t+1 by omega) q
  rw [changed,rest p l,at_first p (q.trans l)] at e
  by_cases g : r=0
  · subst r
    simp [Parking.blend,stop,size] at e ⊢
    linarith
  simp [Parking.blend,stop,g] at e ⊢
  linarith

theorem earlier_plan (p : present w t (capacity t)) {N} (l : N≤t) {r} (q : r≤N) :
    w N r=Single.plan N (2^(t-N)) 0 N r := by
  have e : Single.population N (2^(t-N)) = capacity t := by
    rw [Single.population,← pow_add,Nat.add_sub_of_le l,capacity]
  rw [snapshot p l q,Single.plan,Single.vote,e,amount]

end Endpoints

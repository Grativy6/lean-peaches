import Courier
namespace OneStep
open RunNames Retired CompleteTable Keep Roof QuietLine
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def twelve := 12
def sixteen := 16
def budget := 192
def top7 := bits7 true true true true true true true
def price (s : Seen) :=
  match count 7 s with
  | 0 | 1 => 0
  | 2 | 3 => 2
  | 4 | 5 => 1
  | _ => 3
def cost (x : Seen) := mass 7 (fun s => price s * ball 7 1 x s)

def WeightLaw : Prop :=
both (eqN (mass seven price) budget)
  (allSeen (fun x => leN (cost x) (times twelve (successor (ball seven zero x top7)))))

def DistinctLaw : Prop :=
allN (fun d => allN (fun m => iffP (FreshPlan d m)
  (both (leN d seven) (leN (addN fifteen (times sixteen d)) m))))

def OneLossLaw : Prop :=
allN (fun m => both (iffP (CopyPlan one m) (leN (times two fifteen) m))
  (iffP (FreshPlan one m) (leN (addN fifteen sixteen) m)))

def LastLaw : Prop :=
both (FreshPlan seven (addN fifteen (times sixteen seven)))
 (allN (fun m => implies (FreshPlan (successor seven) m) (eqN zero one)))

def testAll (f : Rule) := mass 7 (fun x => if f x = 0 then 1 else 2)
theorem fromTest {f : Rule} (stable : stableOn 7 f) (ok : testAll f = 128) (s : Seen) : f s = 0 := by
  have e := every_one 7 (fun x => if f x = 0 then 1 else 2)
    (by intro x y h; dsimp only; rw [stable x y h]) (by intro x; split <;> decide) ok s
  split at e
  · assumption
  · contradiction

theorem stable_ball (k : Nat) (s : Seen) :
    ∀ x y : Seen, (∀ i, i<7 → x i = y i) → ball 7 k x s = ball 7 k y s := by
  intro x y eq
  have h := stable_score 7 k [s] x y eq
  simp only [score,Nat.add_zero] at h
  have sym (v : Seen) : Dist 7 v s = Dist 7 s v := Nat.add_comm _ _
  unfold ball at *
  rwa [sym x,sym y]

def extra (x : Seen) := cost x - 12*(ball 7 0 x top7 + 1)

theorem weight_law : WeightLaw := by
  refine ⟨by change mass 7 price = 192; decide +kernel,?_⟩
  have stable : stableOn 7 extra := by
    intro x y eq
    have a : cost x = cost y := by
      unfold cost
      congr 1
      funext s
      rw [stable_ball 1 s x y eq]
    unfold extra
    rw [a,stable_ball 0 top7 x y eq]
  have ok : testAll extra = 128 := by decide +kernel
  exact fun x => Nat.le_of_sub_eq_zero (fromTest stable ok x)

def layer (i : Nat) : Frame := (empty::tray).map (fun x => Roof.flip x i)
def spare : Nat → Frame
  | 0 => tray
  | i+1 => layer i ++ spare i

theorem all_distinct : Fresh (spare 7) := by
  have stable : stableOn 7 (fun x => score 7 0 (spare 7) x - 1) := by
    intro x y eq
    dsimp only
    rw [stable_score 7 0 (spare 7) x y eq]
  have ok : testAll (fun x => score 7 0 (spare 7) x - 1) = 128 := by decide +kernel
  exact fun x => Nat.le_of_sub_eq_zero (fromTest stable ok x)

theorem price_zero (s : Seen) (h : Dist 7 empty s ≤ 1) : price s = 0 := by
  have t (n : Nat) : Dist n empty s = count n s := by
    unfold Dist addN gap
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [count,count,count];simp [empty] at ih ⊢; omega
  rw [t] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e|e <;> simp [price,e]

theorem charge (r : Frame) : mass 7 (fun s => price s * score 7 1 r s) ≤
    12 * (r.length + score 7 0 r top7) := by
  induction r with
  | nil =>
    have e : (fun s => price s * score 7 1 [] s) = fun _ => 0 := by funext; simp [score]
    simp [e,constant_mass]
  | cons x r ih =>
    have unit : mass 7 (fun s => price s * ball 7 1 x s) ≤ 12*(ball 7 0 x top7+1) := weight_law.2 x
    have e : (fun s => price s * score 7 1 (x::r) s) =
        fun s => price s * ball 7 1 x s + price s * score 7 1 r s :=
      funext fun s => Nat.mul_add _ _ _
    rw [e,mass_add,List.length_cons,score]; omega

theorem fresh_bound (r : Frame) (d : Nat) (single : Fresh r) (h : Margin d r) :
    d ≤ 7 ∧ 15 + 16*d ≤ r.length := by
  have lo := mass_ge (n:=7) (f:=fun s => (d+1)*price s) (g:=fun s => price s * score 7 1 r s)
    (by
      intro s
      by_cases e : Dist 7 empty s ≤ 1
      · simp [price_zero s e]
      · rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (h s (show 2 ≤ Dist 7 empty s by omega)))
  rw [mass_scale,show mass 7 price = 192 from weight_law.1] at lo
  have hi := charge r
  have cap : score 7 0 r top7 ≤ 1 := single top7
  have bound := mass_ge (n:=7) (f:=score 7 0 r) (g:=fun _ => 1) single
  rw [score_mass,constant_mass] at bound
  change r.length * 1 ≤ 128 * 1 at bound
  omega

theorem shift_eq (n : Nat) (x y : Seen) (i : Nat) :
    Dist n (Roof.flip x i) y = Dist n x (Roof.flip y i) := by
  have tick (k : Nat) (u v : Seen) :
      Dist (k+1) u v = Dist k u v + (if u k = v k then 0 else 1) := by
    unfold Dist addN gap; rw [count,count]
    cases u k <;> cases v k <;> simp <;> omega
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [tick,tick,ih]
    by_cases h : k=i
    · subst k; cases a : x i <;> cases b : y i <;> simp [Roof.flip,a,b]
    · simp [Roof.flip,h]

theorem layer_one (i : Nat) (s : Seen) : score 7 1 (layer i) s = 1 := by
  have mapped (r : Frame) :
      score 7 1 (r.map (fun x => Roof.flip x i)) s = score 7 1 r (Roof.flip s i) := by
    induction r with
    | nil => rfl
    | cons x r ih => rw [List.map_cons,score,score,ih,ball,ball,shift_eq]
  exact (mapped (empty::tray)).trans (inventory_law.2 (Roof.flip s i))

theorem smaller (i j : Nat) (e : i ≤ j) (s : Seen) :
    score 7 0 (spare i) s ≤ score 7 0 (spare j) s := by
  induction j with
  | zero => have u : i=0 := by omega
            rw [u]; exact Nat.le_refl _
  | succ j ih =>
    by_cases u : i = j+1
    · rw [u]; exact Nat.le_refl _
    · rw [spare,sum_rows]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_left _ _)

theorem spare_upper (d : Nat) :
    (spare d).length = 15+16*d ∧ Margin d (spare d) := by
  induction d with
  | zero => exact ⟨rfl,fun s h => Nat.le_of_eq (tray_far s h).symm⟩
  | succ d ih =>
    constructor
    · rw [spare,List.length_append,ih.1,layer,List.length_map,show (empty::tray).length = 16 from rfl]; omega
    · intro s far
      change d+1+1 ≤ score 7 1 (spare (d+1)) s
      have h : d+1 ≤ score 7 1 (spare d) s := ih.2 s far
      rw [spare,sum_rows,layer_one]; omega

theorem distinct_law : DistinctLaw := by
  intro d m
  constructor
  · rintro ⟨r,l,f,h⟩
    have a := fresh_bound r d f ((loss_law d r).mp h)
    exact ⟨a.1,Nat.le_trans a.2 l⟩
  · rintro ⟨limit,rows⟩
    exact ⟨spare d,Nat.le_trans (Nat.le_of_eq (spare_upper d).1) rows,
      fun s => Nat.le_trans (smaller d 7 limit s) (all_distinct s),
      (loss_law _ _).mpr (spare_upper d).2⟩

theorem one_loss_law : OneLossLaw := by
  intro m
  constructor
  · exact copy_law 1 m
  · exact ⟨fun h => ((distinct_law 1 m).mp h).2,fun h => (distinct_law 1 m).mpr ⟨by exact Nat.zero_lt_succ 6,h⟩⟩

theorem last_law : LastLaw := by
  refine ⟨(distinct_law _ _).mpr ⟨Nat.le_refl _,Nat.le_refl _⟩,?_⟩
  intro m h
  have e : 8 ≤ 7 := ((distinct_law 8 m).mp h).1
  exact (Nat.not_succ_le_self _ e).elim
end OneStep

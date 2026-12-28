import Seven
namespace OneStep
open RunNames Retired CompleteTable Keep Roof QuietLine

-- Drop at most d occurrences. The implicit empty observation is outside the parcel.
inductive Delivery : Nat → Frame → Frame → Prop
  | done (d : Nat) : Delivery d [] []
  | keep {d r t} (x : Seen) (step : Delivery d r t) : Delivery d (x::r) (x::t)
  | skip {d r t} (x : Seen) (step : Delivery d r t) : Delivery (d+1) (x::r) t

def Survives : Nat → Frame → Prop :=
fun d r => allFrame (fun t => implies (Delivery d r t) (Works seven t zero zero one))

def Margin : Nat → Frame → Prop :=
fun d r => allSeen (fun s => implies (leN two (Dist seven empty s))
  (leN (successor d) (score seven one r s)))

def Fresh : Frame → Prop :=
fun r => allSeen (fun s => leN (score seven zero r s) one)

def CopyPlan : Nat → Nat → Prop :=
fun d m => someFrame (fun r => both (leN (size r) m) (Survives d r))

def FreshPlan : Nat → Nat → Prop :=
fun d m => someFrame (fun r => both (leN (size r) m) (both (Fresh r) (Survives d r)))

def LossLaw : Prop :=
allN (fun d => allFrame (fun r => iffP (Survives d r) (Margin d r)))

def CopyLaw : Prop :=
allN (fun d => allN (fun m =>
  iffP (CopyPlan d m) (leN (times fifteen (successor d)) m)))

theorem remaining {d : Nat} {r t : Frame} (h : Delivery d r t) (s : Seen) :
    score 7 1 r s ≤ score 7 1 t s + d := by
  induction h with
  | done => simp [score]
  | keep x _ ih => rw [score,score]; omega
  | skip x _ ih =>
    rw [score]
    unfold ball
    split <;> omega

theorem erase_near (s : Seen) (r : Frame) (d : Nat) (h : score 7 1 r s ≤ d) :
    ∃ t, Delivery d r t ∧ score 7 1 t s = 0 := by
  induction r generalizing d with
  | nil => exact ⟨[],.done d,rfl⟩
  | cons x r ih =>
    rw [score] at h
    by_cases e : Dist 7 x s ≤ 1
    · have o : ball 7 1 x s = 1 := ite_eq_left e
      cases d with
      | zero => omega
      | succ d =>
        obtain ⟨t,h1,h2⟩ := ih d (by omega)
        exact ⟨t,.skip x h1,h2⟩
    · obtain ⟨t,h1,h2⟩ := ih d (by omega)
      exact ⟨x::t,.keep x h1,by simp [score,ball,e,h2]⟩

theorem loss_law : LossLaw := by
  intro d r
  constructor
  · intro h s far
    change 2 ≤ Dist 7 empty s at far
    change d+1 ≤ score 7 1 r s
    by_cases small : score 7 1 r s ≤ d
    · obtain ⟨t,ok,e⟩ := erase_near s r d small
      have need := (near_iff 7 1 t s).mp (((uniform_law 7 t 0 0 1).mp (h t ok)) s)
      rw [load,score,e,ball,ite_eq_right (by omega)] at need
      contradiction
    · omega
  · intro h t ok
    apply (uniform_law 7 t 0 0 1).mpr
    intro s
    apply (near_iff 7 1 t s).mpr
    rw [load,score,ball]
    split
    · omega
    · have low : d+1 ≤ score 7 1 r s := h s (show 2 ≤ Dist 7 empty s by omega)
      have kept := remaining ok s
      omega

theorem mass_scale (n c : Nat) (f : Rule) :
    mass n (fun s => c * f s) = c * mass n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [mass,mass,ih,ih,Nat.mul_add]

theorem sum_rows (n k : Nat) (r t : Frame) (s : Seen) :
    score n k (r ++ t) s = score n k r s + score n k t s := by
  induction r with
  | nil => simp [score]
  | cons x r ih => simp only [List.cons_append,score,ih,Nat.add_assoc]

theorem copy_bound (d : Nat) (r : Frame) (h : Margin d r) : 15*(d+1) ≤ r.length := by
  have bound := mass_ge (n:=7) (f:=fun _ => d+1)
    (g:=fun s => (d+1) * ball 7 1 empty s + score 7 1 r s) (by
      intro s; rw [ball];split
      · simp
      · have lo : d+1 ≤ score 7 1 r s := h s (show 2 ≤ Dist 7 empty s by omega)
        omega)
  rw [constant_mass,mass_add,mass_scale,one_mass,score_mass] at bound
  change 128 * (d+1) ≤ (d+1) * 8 + r.length * 8 at bound
  omega

theorem tray_far (s : Seen) (far : leN two (Dist seven empty s)) : score 7 1 tray s = 1 := by
  have e : load 7 tray 1 s = 1 := inventory_law.2 s
  change 2 ≤ Dist 7 empty s at far
  rwa [load,score,ball,ite_eq_right (by omega),Nat.zero_add] at e

def copies : Nat → Frame
  | 0 => tray
  | d+1 => tray ++ copies d

theorem copy_upper (d : Nat) :
    (copies d).length = 15*(d+1) ∧ Margin d (copies d) := by
  induction d with
  | zero => exact ⟨rfl,fun s h => Nat.le_of_eq (tray_far s h).symm⟩
  | succ d ih =>
    constructor
    · rw [copies,List.length_append,ih.1,show tray.length = 15 from rfl]; omega
    · intro s far
      change d+1+1 ≤ score 7 1 (copies (d+1)) s
      have h : d+1 ≤ score 7 1 (copies d) s := ih.2 s far
      rw [copies,sum_rows,tray_far s far]; omega

theorem copy_law : CopyLaw := by
  intro d m
  constructor
  · rintro ⟨r,l,h⟩
    exact Nat.le_trans (copy_bound _ _ ((loss_law d r).mp h)) l
  · intro h
    exact ⟨copies d,Nat.le_trans (Nat.le_of_eq (copy_upper d).1) h,
      (loss_law _ _).mpr (copy_upper d).2⟩
end OneStep

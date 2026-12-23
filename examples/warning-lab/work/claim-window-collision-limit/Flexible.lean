import EvenRounds

namespace DrawBatches

/-- A reader can change the number of tests as well as their positions.
    The cost limit must hold along each possible path. Empty rounds are legal. -/
def Flexible (N : Nat) : Nat → Nat → (Nat → Prop) → Prop
  | 0, _, live => ∀ p q, live p → live q → p=q
  | r+1, t, live =>
    ∃ ds : List Nat, ds.length≤t ∧ (∀ d∈ds, d<N) ∧
      ∀ p, live p → Flexible N r (t-ds.length)
        (fun q => live q ∧ output ds q=output ds p)

def plan (r t : Nat) := if r=0 then [] else spread r t

theorem allowance (r t : Nat) :
    (plan r t).length=r ∧ (plan r t).sum≤t := by
  by_cases hr : r=0
  · simp [plan,hr]
  have ok := (distribution r t (Nat.pos_of_ne_zero hr)).2
  simp only [plan,hr,↓reduceIte]
  exact ⟨ok.1,Nat.le_of_eq ok.2⟩

theorem after_batch {t b : Nat} (r : Nat) (h : b≤t) :
    (b+1)*capacity (plan r (t-b)) ≤ capacity (plan (r+1) t) := by
  obtain ⟨u,v⟩ := allowance r (t-b)
  obtain ⟨balanced,len,cost⟩ := distribution (r+1) t (Nat.succ_pos _)
  rw [show plan (r+1) t = spread (r+1) t by simp [plan]]
  exact best (xs:=b::plan r (t-b)) balanced
    (by rw [List.sum_cons];omega) (by rw [List.length_cons,u,len])

theorem too_many {N : Nat} (r t : Nat) {live : Nat → Prop} (a : Nat)
    (all : ∀ x, a≤x → x≤a+capacity (plan r t) → live x) : ¬Flexible N r t live := by
  induction r generalizing t live a with
  | zero =>
    intro one
    have := one a (a+1) (all _ (Nat.le_refl _) (Nat.le_add_right _ _))
      (all _ (Nat.le_succ _) (by simp [plan,capacity]))
    omega
  | succ r ih =>
    rw [Flexible]
    rintro ⟨ds,size,_,next⟩
    let b := ds.length
    let c := capacity (plan r (t-b))
    have room : (b+1)*c≤capacity (plan (r+1) t) := after_batch r size
    have every (j : Nat) (low : j≤b+1) : j≤votes ds (a+j*c) := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j prev =>
        have rel := prev (by omega)
        have lim := Nat.mul_le_mul_right c low
        have cap : a+(j+1)*c≤a+capacity (plan (r+1) t) := Nat.add_le_add_left (Nat.le_trans lim room) _
        have monotone : a+j*c≤a+(j+1)*c := by rw [Nat.succ_mul];omega
        have strict : votes ds (a+j*c) ≠ votes ds (a+(j+1)*c) := by
          intro same
          have z := next (a+j*c) (all _ (by omega) (by omega))
          apply ih (t-b) (a+j*c) _ z
          intro x l h
          have up : x≤a+(j+1)*c := by
            change x≤a+j*c+c at h
            rw [Nat.succ_mul]
            omega
          exact ⟨all _ (by omega) (by omega),between l up same⟩
        have inc := (ordered ds monotone).1
        omega
    have excess := Nat.le_trans (every _ (Nat.le_refl _)) (votes_le _ _)
    unfold b at excess
    omega


theorem allow_flexible {N t : Nat} {live : Nat → Prop}
    (bs : List Nat) (ok : bs.sum≤t) (w : Solves N bs live) :
    Flexible N bs.length t live := by
  induction bs generalizing t live with
  | nil => exact w
  | cons b bs ih =>
    rw [Solves] at w
    obtain ⟨ds,h,legalDs,next⟩ := w
    rw [List.sum_cons] at ok
    rw [List.length_cons,Flexible]
    exact ⟨ds,by omega,legalDs,fun p l => ih (by omega) (next p l)⟩

theorem flexible_iff (N r t : Nat) :
    Flexible N r t (fun p => p≤N) ↔ N+1≤capacity (plan r t) := by
  constructor
  · intro works
    by_cases ok : N+1≤capacity (plan r t)
    · exact ok
    exact (too_many r t 0 (live:=fun p => p≤N) (by intro x _ h;omega) works).elim
  · intro cap
    have limit := allowance r t
    have ok := allow_flexible _ limit.2 ((capacity_iff _ _).mpr cap)
    rw [limit.1] at ok
    exact ok

theorem no_discount (N r t : Nat) :
    Flexible N r t (fun p => p≤N) ↔ budget N r t := by
  constructor
  · intro f
    have z := allowance r t
    exact ⟨_,z.1,z.2,(capacity_iff _ _).mpr ((flexible_iff _ _ _).mp f)⟩
  · rintro ⟨bs,len,cost,h⟩
    rw [←len]
    exact allow_flexible bs cost h

theorem even_today :
    ¬Flexible 100 6 7 (fun p => p≤100) ∧ Flexible 100 7 7 (fun p => p≤100) := by
  rw [flexible_iff,flexible_iff]
  decide

theorem seventeen_choices :
    least 16 1 16 ∧ least 16 2 7 ∧ least 16 3 5 ∧ least 16 4 5 ∧ least 16 5 5 := by
  exact ⟨tight (by decide) (by decide) (by decide),
    tight (by decide) (by decide) (by decide),tight (by decide) (by decide) (by decide),
    tight (by decide) (by decide) (by decide),tight (by decide) (by decide) (by decide)⟩

end DrawBatches

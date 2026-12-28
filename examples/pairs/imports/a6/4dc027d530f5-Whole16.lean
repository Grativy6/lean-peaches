import Joint16
namespace Window.Cuts
-- Compare with all lengths. Adding the same positive amount per question
-- preserves the ordering at length sixteen and can exclude longer rivals.
def raised (p : Tariff) (v x : ℕ) := p x+(v+1)
def target (v : ℕ) := v+16*(v+1)
def whole (p : Tariff) (v : ℕ) (xs : Sheet) :=
  wins xs ∧ bill p xs=v ∧ ∀ ys,wins ys → v≤bill p ys
def survives (xs : Sheet) := xs.length=16 ∧ ∃ p,distinct p ∧
  whole p (bill p xs) xs ∧ ∀ ys, whole p (bill p xs) ys → ys.Perm xs

theorem preserves (p : Tariff) (v : ℕ) (h : distinct p) : distinct (raised p v) := by
  exact ⟨fun _ _ => by unfold raised;omega,
    fun i j a b e => h.2 _ _ a b (Nat.add_right_cancel e)⟩

theorem total (p : Tariff) (v : ℕ) (xs : Sheet) :
    bill (raised p v) xs=bill p xs+xs.length*(v+1) := by
  unfold bill
  induction xs with
  | nil => simp
  | cons x s ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih]
    unfold raised
    ring

theorem transfer (p : Tariff) (v : ℕ) (xs : Sheet) :
    whole (raised p v) (target v) xs ↔ winner p v xs := by
  unfold whole winner target
  rw [total]
  constructor
  · rintro ⟨h,e,g⟩
    have size := floor _ h
    have len_ : xs.length=16 := by
      by_contra! ne
      have t := Nat.mul_le_mul_right (v+1) (show 17≤xs.length by omega)
      omega
    rw [len_] at e
    refine ⟨⟨h,len_⟩,by omega,?_⟩
    rintro y ⟨a,b⟩
    specialize g _ a
    rw [total,b] at g
    omega
  · rintro ⟨⟨h,l⟩,e,g⟩
    refine ⟨h,by rw [l,e],?_⟩
    intro y hy
    rw [total]
    have le := floor _ hy
    rcases le.eq_or_lt with e|u
    · have := g _ ⟨hy,e.symm⟩
      rw [←e]
      omega
    · have t := Nat.mul_le_mul_right (v+1) u
      omega

theorem survivor (xs : Sheet) : survives xs ↔ possible xs := by
  constructor
  · rintro ⟨l,p,u,⟨h,e,g⟩,one⟩
    refine ⟨p,u,⟨⟨h,l⟩,e,fun y m => g y m.1⟩,?_⟩
    exact fun ys a => one ys ⟨a.1.1,a.2.1,g⟩
  · rintro ⟨p,u,d,one⟩
    have l := d.1.2
    refine ⟨l,raised p (bill p xs),preserves _ _ u,?_⟩
    rw [total,l]
    exact ⟨(transfer _ _ _).mpr d,fun _ h => one _ ((transfer _ _ _).mp h)⟩

theorem global_count : exactCount survives 61 := by
  obtain ⟨s,h,t⟩ := count_lone
  exact ⟨s,h,fun xs => (t xs).trans (survivor xs).symm⟩

theorem global_eight : offered (whole (raised rate 548) (target 548)) 8 := by
  obtain ⟨s,l,a,t⟩ := reached
  exact ⟨s,l,a,fun xs m => (transfer _ _ _).mpr (t xs m)⟩

end Window.Cuts

import StartInterval
import Capacity
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Finset

variable {N d B q a x y l r m : ℕ} {P S : ℕ → Prop}

def Names (P : ℕ → Prop) (m : ℕ) :=
  ∃ save : ℕ → Fin m, ∃ read : Fin m → ℕ, ∀ x, P x → read (save x)=x

def OnPlans (P : ℕ → Prop) (q m : ℕ) := ∀ S, Known q P S → Names S m

def slots (l r q : ℕ) := (r-l)/q+1

def lane (l q t : ℕ) (x : ℕ) := ∃ j : Fin t, x=l+q*j.val

theorem minimal {t : ℕ} {f : ℕ → ℕ} (inside : ∀ i<t, P (f i))
    (apart : ∀ i<t, ∀ j<t, f i=f j → i=j) (h : Names P m) : t≤m := by
  obtain ⟨save,read,ok⟩ := h
  apply WispCapacity.capacity (fun i : Fin t => save (f i.val))
  intro i j eq
  exact Fin.ext (apart _ i.isLt _ j.isLt
    ((ok _ (inside i i.isLt)).symm.trans ((congrArg read eq).trans (ok _ (inside j j.isLt)))))

theorem available {f : ℕ → ℕ} (pos : 0<m)
    (inside : ∀ x, S x → f x<m)
    (apart : ∀ x y, S x → S y → f x=f y → x=y) :
    Names S m := by
  classical
  let save := fun x => (⟨f x%m,Nat.mod_lt _ pos⟩ : Fin m)
  have recovery (i : Fin m) : ∃ y, ∀ x, S x → save x=i → y=x := by
    by_cases witness : ∃ y, S y ∧ save y=i
    · obtain ⟨y,hy,ey⟩ := witness
      refine ⟨y,?_⟩
      intro x hx ex
      have e : f y%m=f x%m := congrArg Fin.val (ey.trans ex.symm)
      rw [Nat.mod_eq_of_lt (inside _ hy),Nat.mod_eq_of_lt (inside _ hx)] at e
      exact apart y x hy hx e
    exact ⟨0,fun x hx ex => (witness ⟨x,hx,ex⟩).elim⟩
  choose read spec using recovery
  exact ⟨save,read,fun x hx => spec _ x hx rfl⟩

theorem plan_price (order : l≤r) (pos : 0<q) (points : ∀ x,P x ↔ l≤x ∧ x≤r) :
    OnPlans P q m ↔ slots l r q≤m := by
  constructor
  · intro accepted
    have live (j : ℕ) (hj : j<slots l r q) : P (l+q*j) := by
      have cap := (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_lt_succ hj)
      rw [mul_comm] at cap
      exact (points _).mpr ⟨Nat.le_add_right _ _,by omega⟩
    have rule : Known q P (lane l q (slots l r q)) := by
      constructor
      · rintro _ ⟨i,rfl⟩;exact live i.val i.isLt
      rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ lt
      have smaller := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left lt)
      rw [add_assoc,←Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left q smaller) _
    apply minimal (f:=fun i => l+q*i) _ _ (accepted _ rule)
    · exact fun i hi => ⟨⟨i,hi⟩,rfl⟩
    intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel e)
  intro enough S h
  have step (x y : ℕ) (hx : S x) (hy : S y) (lt : x<y) :
      (x-l)/q < (y-l)/q := by
    have b := h.2 _ _ hx hy lt
    have a := ((points _).mp (h.1 _ hx)).1
    have e := Nat.div_le_div_right (c:=q) (by omega : x-l+q≤y-l)
    rwa [Nat.add_div_right _ pos] at e
  apply available (f:=fun x => (x-l)/q) (lt_of_lt_of_le (Nat.succ_pos _) enough)
  · intro x hx
    have e := ((points _).mp (h.1 _ hx)).2
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right e _))) enough
  intro x y hx hy e
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (step x y hx hy lt).ne e |>.elim
  · exact eq
  exact (step y x hy hx gt).ne e.symm |>.elim

theorem all_price (order : l≤r) (points : ∀ x,P x ↔ l≤x ∧ x≤r) :
    Names P m ↔ r-l+1≤m := by
  have shared : OnPlans P 1 m ↔ Names P m := by
    constructor
    · exact fun h => h P ⟨fun _ h => h,fun _ _ _ _ h => h⟩
    rintro ⟨save,read,h⟩ S spec
    exact ⟨save,read,fun x hx => h x (spec.1 x hx)⟩
  rw [←shared,plan_price order (by decide) points,slots,Nat.div_one]

end Window.BlockPrice

import NoEcho
noncomputable section
namespace Window.Live
open Window.Warning Window.Warning.Lift Window.K

variable {α : Type}

-- The starting index n is undisclosed but at least L. The private code
-- is fixed at the start. All future offsets must be answered correctly.
def Predict (see : ℕ → α) (k L s : ℕ) :=
  ∃ save : ℕ → Fin s, ∃ read : α → Fin s → ℕ → Prop,
    ∀ n≥L, ∀ t, read (see n) (save n) t ↔ Extra (n+t) k

def Phase (see : ℕ → α) (D : ℕ) :=
  ∀ x y, see x=see y ↔ x%D=y%D

theorem join_iff (see : ℕ → α) (k L s : ℕ) : Predict see k L s ↔
    ∃ save : ℕ → Fin s, ∀ x≥L, ∀ y≥L, see x=see y → save x=save y → Same k x y := by
  constructor
  · rintro ⟨save,read,ok⟩
    refine ⟨save,?_⟩
    intro x xl y yl e f t
    rw [←ok x xl,←ok y yl,e,f]
  · rintro ⟨save,h⟩
    refine ⟨save,fun p v t => ∃ x≥L, see x=p ∧ save x=v ∧ Extra (x+t) k,?_⟩
    intro n lo t
    exact ⟨fun ⟨x,xl,e,f,hit⟩ => (h x xl n lo e f t).mp hit,
      fun hit => ⟨n,lo,rfl,rfl,hit⟩⟩

theorem transfer {β : Type} {see : ℕ → α} {alt : ℕ → β} {k L s : ℕ}
    (more : ∀ x y, alt x=alt y → see x=see y) (h : Predict see k L s) :
    Predict alt k L s := by
  obtain ⟨save,ok⟩ := (join_iff _ _ _ _).mp h
  exact (join_iff _ _ _ _).mpr ⟨save,fun x xl y yl e => ok x xl y yl (more _ _ e)⟩

theorem private_lower {see : ℕ → α} {k L s D : ℕ} (hk : 0<k) (pd : 0<D)
    (phase : Phase see D) (ok : Predict see k L (s+1)) :
    ∀ n≥L+s*D, ¬ Extra n k := by
  intro n ge hit
  obtain ⟨save,good⟩ := (join_iff _ _ _ _).mp ok
  let start (i : Fin (s+2)) := L+i.val*D
  have sep (i j : Fin (s+2)) (lt : i<j) : save (start i) ≠ save (start j) := by
    intro eq
    have e : see (start i)=see (start j) :=
      (phase _ _).mpr (by simp [start])
    have lo : start i≤n := le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : i.val≤s)) L) ge
    have xy : start i<start j := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt pd) _
    exact separate hk xy lo hit (good _ (Nat.le_add_right _ _) _ (Nat.le_add_right _ _) e eq)
  have bad : s+2 ≤ s+1 := by
    apply WispCapacity.capacity (fun i : Fin (s+2) => save (start i))
    intro i j eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact (sep i j lt eq).elim
    · exact same
    · exact (sep j i gt eq.symm).elim
  omega

def note (L s D n : ℕ) : Fin (s+1) :=
  ⟨min ((n-L)/D) s,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem subtract_same {L x y D : ℕ} (xl : L≤x) (yl : L≤y) (e : x%D=y%D) :
    (x-L)%D=(y-L)%D := by
  obtain ⟨a,b,g⟩ := Nat.mod_eq_mod_iff.mp e
  exact Nat.mod_eq_mod_iff.mpr ⟨a,b,by omega⟩

theorem private_upper {see : ℕ → α} {k L s D : ℕ} (pd : 0<D) (phase : Phase see D)
    (stop : ∀ n≥L+s*D, ¬ Extra n k) : Predict see k L (s+1) := by
  refine (join_iff _ _ _ _).mpr ⟨note L s D,?_⟩
  intro x xl y yl a b t
  have eq : min ((x-L)/D) s = min ((y-L)/D) s := congrArg Fin.val b
  by_cases low : (x-L)/D<s
  · have u : (x-L)/D=(y-L)/D := by omega
    have e := Nat.mod_add_div (x-L) D
    rw [subtract_same xl yl ((phase x y).mp a),u,Nat.mod_add_div] at e
    rw [show x=y by omega]
  · have far (n : ℕ) (le : s≤(n-L)/D) (ge : L≤n) : L+s*D ≤ n+t := by
      have := (Nat.le_div_iff_mul_le pd).mp le
      omega
    exact iff_of_false (stop _ (far x (by omega) xl)) (stop _ (far y (by omega) yl))

-- No assumption that a last hit exists.
theorem cutoff {see : ℕ → α} {k L s D : ℕ} (hk : 0<k) (pd : 0<D) (phase : Phase see D) :
    Predict see k L (s+1) ↔ ∀ n≥L+s*D, ¬ Extra n k :=
  ⟨private_lower hk pd phase,private_upper pd phase⟩

end Window.Live

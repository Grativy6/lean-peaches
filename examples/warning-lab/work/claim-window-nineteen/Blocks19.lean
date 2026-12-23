import OnlyCorner

namespace Window.Nineteen
open Window.Growing Finset Classical
noncomputable section

def due (k : ℕ) := 18*19^k
def first (k b : ℕ) := Attainable 16 (19^(k+1)) b
def slot : ℕ → ℕ
  | 0 => 5
  | d+1 => corner d

def loss (s n : ℕ) := tally n (fun i => stop (s+i)≠none)

theorem due_pos (k : ℕ) : 0<due k := by unfold due;positivity

theorem next_due (k : ℕ) : due (k+1)=due k*19 := by rw [due,due,pow_succ,mul_assoc]

theorem first_iff {k x y : ℕ} (same : x ≡ y [MOD due k]) : first k x ↔ first k y :=
  periodic_exponents ((cycle_exact k _ _).mpr same)

theorem slot_ok (k : ℕ) : first k (slot k) := by
  cases k with
  | zero => rw [first,pow_one];exact (Window.PrimeBand.rule19 _).mpr (by decide)
  | succ d => exact pass_corner d

theorem final_iff (k b : ℕ) (diff : ¬ b ≡ slot k [MOD due k]) :
    stop b=none ↔ first k b := by
  cases k with
  | zero =>
    have e : b%18≠5 := diff
    rw [first,pow_one,Window.PrimeBand.rule19,stop]
    by_cases z : b%18=17 <;> simp [z,e]
  | succ d => exact away d b diff

theorem one_pass (k : ℕ) :
    tally (due k) (fun x => ¬first k x)=79*due k/720 := by
  cases k with
  | zero =>
    have eq : group (due 0) (fun x => ¬first 0 x)={17} := by
      ext x
      rw [item,mem_singleton,first,pow_one,Window.PrimeBand.rule19,due,pow_zero,mul_one]
      omega
    rw [tally,eq,card_singleton]
    decide
  | succ d =>
    have t := separate (period d) (Pass d) (fun x => ¬Pass d x) (by tauto)
    have all : tally (period d) (fun x => Pass d x ∨ ¬Pass d x)=period d := by
      have g : group (period d) (fun x => Pass d x ∨ ¬Pass d x)=range (period d) := by
        ext;simp [item,Classical.em]
      rw [tally,g,card_range]
    rw [all] at t
    change tally (period d) (fun x => ¬Pass d x)=79*period d/720
    change period d=survivors d+_ at t
    have := floor_law d
    omega

theorem rotate (k s : ℕ) :
    tally (due k) (fun x => ¬first k (s+x))=79*due k/720 := by
  rw [←one_pass]
  let m := due k
  let f : Fin m → Fin m := fun i => ⟨(s+i.val)%m,Nat.mod_lt _ (due_pos k)⟩
  have inj : Function.Injective f := by
    intro a b same
    have h : s+a.val ≡ s+b.val [MOD m] := congrArg Fin.val same
    exact Fin.ext ((Nat.ModEq.add_left_cancel' _ h).eq_of_lt_of_lt a.isLt b.isLt)
  have shift (i : ℕ) : first k ((s+i)%m) ↔ first k (s+i) :=
    first_iff (Nat.mod_modEq _ _)
  unfold tally
  apply card_bij (fun i _ => (s+i)%m)
  · intro i hi
    exact item.mpr ⟨Nat.mod_lt _ (due_pos _),mt (shift _).mp (item.mp hi).2⟩
  · intro i a j b same
    exact (Nat.ModEq.add_left_cancel' s same).eq_of_lt_of_lt (item.mp a).1 (item.mp b).1
  · intro j hj
    obtain ⟨i,e⟩ := Finite.surjective_of_injective inj ⟨j,(item.mp hj).1⟩
    have q : (s+i.val)%m=j := congrArg Fin.val e
    refine ⟨i.val,item.mpr ⟨i.isLt,?_⟩,q⟩
    exact mt ((shift _).mpr) (by rw [q];exact (item.mp hj).2)

def extra (k s : ℕ) := group (due k)
  (fun i => s+i ≡ slot k [MOD due k] ∧ stop (s+i)≠none)

theorem extra_bound (k s : ℕ) : (extra k s).card≤1 := by
  apply card_le_one.mpr
  intro i a j b
  obtain ⟨m,x,_⟩ := item.mp a
  obtain ⟨n,y,_⟩ := item.mp b
  exact (Nat.ModEq.add_left_cancel' s (x.trans y.symm)).eq_of_lt_of_lt m n

theorem block (k s : ℕ) :
    loss s (due k)=79*due k/720+(extra k s).card := by
  let B := fun i => ¬first k (s+i)
  let C := fun i => s+i ≡ slot k [MOD due k] ∧ stop (s+i)≠none
  have sep : ∀ i, B i → ¬C i :=
    fun _ bad h => bad ((first_iff h.1).mpr (slot_ok k))
  have eq (i : ℕ) : stop (s+i)≠none ↔ B i ∨ C i := by
    by_cases same : s+i ≡ slot k [MOD due k]
    · have h := (first_iff same).mpr (slot_ok k)
      simp [B,C,same,h]
    · simp only [B,C,same,false_and,or_false,Ne,final_iff _ _ same]
  rw [loss,same_tally (Q:=fun x => B x ∨ C x) (fun i _ => eq i),separate _ B C sep]
  exact congrArg (fun x => x+(extra k s).card) (rotate k s)

end
end Window.Nineteen

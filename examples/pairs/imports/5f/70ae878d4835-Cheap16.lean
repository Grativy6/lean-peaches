import Rates16
namespace Window.Cuts

variable {p : Tariff} {v i j k : ℕ} {zs : Sheet}

def paid (p : Tariff) (v i j k : ℕ) (zs : Sheet) :=
  (i=0 ∨ 4*bill p a4=v) ∧ (j=0 ∨ 4*bill p b4=v) ∧ (k=0 ∨ 4*bill p c4=v) ∧
  ∀ x∈zs, 2*bill p (block x)=v

theorem equal_step {u : ℕ} (h : i*v=4*(i*u)) : i=0 ∨ 4*u=v := by
  by_cases g : i=0
  · exact Or.inl g
  · exact Or.inr (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero g) (by rw [Nat.mul_left_comm,←h]))

theorem paid_extra (q : Quote p v) (g : ∀ x∈zs, x∈posts)
    (e : zs.length*v=2*bill (fun y => bill p (block y)) zs) :
    ∀ x∈zs, 2*bill p (block x)=v := by
  induction zs with
  | nil => simp
  | cons y ys ih =>
    have tail := fun z (m : z∈ys) => g z (List.mem_cons_of_mem _ m)
    have t := charge q tail
    have a := q.pe y (g y List.mem_cons_self)
    rw [List.length_cons,Nat.succ_mul] at e
    change _ = 2*(bill p (block y)+bill (fun z => bill p (block z)) ys) at e
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · omega
    · exact ih tail (by omega) x m

theorem paid_if (q : Quote p v) (h : regular i j k zs) (b : bill p (pieces i j k zs)=v) :
    paid p v i j k zs := by
  have t := congrArg (· * v) h.2
  simp only [Nat.add_mul,Nat.mul_assoc] at t
  have w := charge q h.1
  have i' := step i q.pa
  have j' := step j q.pb
  have k' := step k q.pc
  rw [pieces_cost] at b
  exact ⟨equal_step (by omega),equal_step (by omega),equal_step (by omega),paid_extra q h.1 (by omega)⟩

theorem priced_all (g : ∀ x∈zs,2*bill p (block x)=v) :
    zs.length*v=2*bill (fun y => bill p (block y)) zs := by
  induction zs with
  | nil => simp [bill]
  | cons x xs ih =>
    have a := g x List.mem_cons_self
    have e := ih (fun y m => g _ (List.mem_cons_of_mem _ m))
    rw [List.length_cons,Nat.succ_mul]
    change _ = 2*(bill p (block x)+bill (fun z => bill p (block z)) xs)
    omega

theorem one_paid {n t : ℕ} (h : n=0 ∨ 4*t=v) : n*v=4*(n*t) := by
  rcases h with rfl|rfl <;> ring

theorem all_paid (h : regular i j k zs) (e : paid p v i j k zs) : bill p (pieces i j k zs)=v := by
  have t := congrArg (· * v) h.2
  simp only [Nat.add_mul,Nat.mul_assoc] at t
  obtain ⟨a,b,c,d⟩ := e
  rw [one_paid a,one_paid b,one_paid c,priced_all d] at t
  rw [pieces_cost]
  omega

end Window.Cuts

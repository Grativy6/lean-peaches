import Panels
namespace Fault

-- A blank consumes one question and one unit of the separate erasure budget.
def Mixed (g : Panel) (f : Label) : Nat → Nat → Pool → Prop
  | 0, _, p => ∀ x y, p x 0 → p y 0 → f x=f y
  | n+1, e, p => ∃ q, legal g q ∧ (∀ b, Mixed g f n e (see p q b)) ∧
                      (∀ j, e=j+1 → Mixed g f n j p)

def Down (p : Pool) := ∀ x i j, i≤j → p x j → p x i
variable {g : Panel} {f : Label}
theorem restrictWin {n : Nat} {p a : Pool}
    (sub : ∀ s k, p s k → a s k) (w : Win g f n a) : Win g f n p := by
  induction n generalizing a p with
  | zero => exact fun x y l r => w x y (sub x 0 l) (sub y 0 r)
  | succ n ih =>
    obtain ⟨q,h,u⟩ := w
    exact ⟨q,h,fun b => ih (fun s _ => sub s _) (u b)⟩

theorem addTime {n m : Nat} {p : Pool}
    (d : Down p) (w : Win g f n p) (more : n≤m) : Win g f m p := by
  induction m with
  | zero => have e : n = 0 := by omega
            subst n
            exact w
  | succ m ih =>
    by_cases eq : n = m+1
    · subst n
      exact w
    refine ⟨g 0, ⟨0,Or.inl rfl⟩,?_⟩
    intro b
    exact restrictWin (fun s k h => d s k (k+diff (g 0 s) b) (by omega) h) (ih (by omega))

theorem downSee {p : Pool} (d : Down p) (q : View) (b : Bool) : Down (see p q b) :=
  fun s _ _ h => d s _ _ (Nat.add_le_add_right h _)

theorem quiet {p : Pool} (d : Down p) (w : Win g f 0 p) (n e : Nat) : Mixed g f n e p := by
  induction n generalizing p e with
  | zero => exact w
  | succ n ih =>
    refine ⟨g 0, ⟨0,Or.inl rfl⟩, ?_, fun j _ => ih d w j⟩
    intro b
    apply ih (downSee d _ _)
    exact restrictWin (fun s i h => d s i (i+diff (g 0 s) b) (by omega) h) w

theorem retry {n e k : Nat} {p : Pool} (d : Down p)
    (w : Win g f k p) (budget : k+e≤n) : Mixed g f n e p := by
  induction n generalizing p e k with
  | zero =>
    have h : k=0 := by omega
    subst k
    exact w
  | succ n ih =>
    by_cases h : k=0
    · subst k
      exact quiet d w _ _
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      obtain ⟨q,hq,r⟩ := w
      exact ⟨q,hq,fun b => ih (downSee d q b) (r b) (by omega),
        fun j hj => ih d (k:=k+1) ⟨q,hq,r⟩ (by omega)⟩

theorem strip {n e : Nat} {p : Pool} (w : Mixed g f n e p) : Win g f (n-e) p := by
  induction n generalizing p e with
  | zero => simpa [Win,Mixed] using w
  | succ n ih =>
    obtain ⟨q,h,ok,blank⟩ := w
    cases e with
    | zero => exact ⟨q,h,fun b => ih (ok b)⟩
    | succ e =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (blank e rfl)

theorem exactFee (g : Panel) (f : Label) (valid : Nat → Prop) (t e n d : Nat)
    (yes : Win g f (d+1) (start valid t)) (no : ¬Win g f d (start valid t)) :
    Mixed g f n e (start valid t) ↔ d+1+e≤n := by
  have down : Down (start valid t) := fun _ _ _ h w => ⟨w.1,Nat.le_trans h w.2⟩
  constructor
  · intro ok
    have ge : ¬ n-e≤d := fun le => no (addTime down (strip ok) le)
    omega
  · exact retry down yes

theorem price (r : Bool) (t e n : Nat) :
    Mixed lamp (target r) n e (start ten t) ↔ 4*t+4+e≤n := by
  exact exactFee _ _ _ _ _ _ (4*t+3) (upper t r) (lower t r)
theorem priceFour (t e n : Nat) :
    Mixed block full n e (start four t) ↔ 3*t+2+e≤n := by
  exact exactFee _ _ _ _ _ _ (3*t+1) (blockUpper t) (blockLower t)
end Fault

import Saturation
namespace Trust
open Warning Clock

abbrev Policy := Nat → Nat → Bool
def keepAll : Policy := fun _ _ => true
def forget : Policy := fun _ _ => false

-- Slot zero starts the run. In a positive slot the quotient is the newest
-- ID and the remainder the older one. Equal names mean just one ID.
def slot (n x y : Nat) := n*y+x+1
def listener (n : Nat) (keep : Policy) : Machine where
  start := 0
  next := fun q z =>
    let x := (q-1)%n
    let y := (q-1)/n
    if q=0 ∨ 1+n*n≤q then slot n z z
    else if z=y ∧ keep x y=true then q else slot n y z
  charge := fun q i => decide (q=0 ∨ (i≠(q-1)%n ∧ i≠(q-1)/n))

variable {n m x y z i : Nat} {keep : Policy} {r : Bool}

theorem fits (hx : x<n) (hy : y<n) : slot n x y < 1+n*n := by
  unfold slot
  have u := Nat.mul_le_mul_left n (show y+1≤n from hy)
  rw [Nat.mul_succ] at u
  omega
theorem fitMachine (keep : Policy) (room : 1+n*n≤m) :
    bounded n m (listener n keep) := by
  refine ⟨show 0<m by omega,?_⟩
  intro q i bound hi
  simp only [listener]
  split
  · exact Nat.lt_of_lt_of_le (fits hi hi) room
  · rename_i active
    have prior := Nat.div_lt_of_lt_mul (show q-1<n*n by omega)
    split
    · exact bound
    · exact Nat.lt_of_lt_of_le (fits prior hi) room

theorem parsed (hx : x<n) (hy : y<n) :
    (slot n x y-1)%n=x ∧ (slot n x y-1)/n=y := by
  simp [slot,Nat.mod_eq_of_lt hx,Nat.mul_add_div (show 0<n by omega),
    Nat.div_eq_of_lt hx]

theorem turn (hx : x<n) (hy : y<n) (keep : Policy) (z : Nat) :
    (listener n keep).next (slot n x y) z =
      if z=y ∧ keep x y=true then slot n x y else slot n y z := by
  obtain ⟨left,right⟩ := parsed hx hy
  have nz : slot n x y≠0 := by unfold slot;omega
  have bound := Nat.not_le_of_gt (fits hx hy)
  simp [listener,left,right,nz,bound]
theorem table (hx : x<n) (hy : y<n) (keep : Policy) (i : Nat) :
    (listener n keep).charge (slot n x y) i=true ↔ (i≠x ∧ i≠y) := by
  obtain ⟨left,right⟩ := parsed hx hy
  have nz : slot n x y≠0 := by unfold slot;omega
  simp [listener,left,right,nz]

theorem rankSurvival (f : State) (good : proper n 2 f) (hi : i<n) (hy : y<n)
    (hx : x<n) (top : f y=2) (neq : i≠y) (different : i≠x)
    (seen : f i≠3) (now : 0<Clock.step true 2 f x i) :
    x=y ∧ 0<f i := by
  have cap := good.1 i hi
  have maxY : f i≠2 := fun e => neq (good.2 i y hi hy (by omega) (by omega) (e.trans top.symm))
  simp only [Clock.step,different,↓reduceIte,fade,show 2+1=3 by rfl,seen,true_and] at now
  split at now
  · rename_i u
    have diff : f i≠f x := fun e => different (good.2 i x hi hx now (by omega) e)
    exact ⟨good.2 x y hx hy (by omega) u.1 (by omega),now⟩
  · omega

theorem survivor {t : List Nat} (ok : lawful r 2 (y::t)) (v : valid n (y::t))
    (hi : i<n) (hx : x<n) (neq : i≠y) (different : i≠x)
    (seen : i∈y::t) (now : live r (x::y::t) i) :
    r=true ∧ x=y ∧ live r (y::t) i := by
  have hy := v y (by simp)
  have old : Clock.run r 2 (y::t) i≠3 :=
    fun h => ((never r (y::t) i).mp h) seen
  cases r with
  | true =>
    have p := (reached v ok).1
    exact ⟨rfl,rankSurvival _ p hi hy hx (by simp [Clock.run,Clock.step]) neq different old now⟩
  | false =>
    have prev : Clock.run false 2 (y::t) i ≤ 1 := by
      have cap : fit n 2 (Clock.run false 2 t) := by
        clear ok v old now seen
        induction t with
        | nil => exact fun _ _ => Nat.le_refl _
        | cons j t ih => exact step_fit ih _
      have a := cap i hi
      simp [Clock.run,Clock.step,fade,neq] at old ⊢
      split at old <;> first | contradiction | simp_all;omega
    change 0<Clock.step false 2 (Clock.run false 2 (y::t)) x i at now
    simp [Clock.step,different,fade,old] at now
    omega

def permits (n : Nat) (r : Bool) (keep : Policy) :=
  r=true → ∀ x y, x<n → y<n → x≠y → keep x y=true

theorem representation (promise : permits n r keep) (h : List Nat)
    (v : valid n (x::h)) (good : lawful r 2 (x::h)) :
    ∃ a, a<n ∧ a∈x::h ∧ after (listener n keep) (x::h)=slot n a x ∧
      ∀ i, i<n → i∈x::h → live r (x::h) i → i=x ∨ i=a := by
  induction h generalizing x with
  | nil =>
    exact ⟨x,v x (by simp),by simp,rfl,fun i _ hi _ => Or.inl (by simpa using hi)⟩
  | cons y t ih =>
    have hx := v x (by simp)
    have vy : valid n (y::t) := fun j mem => v _ (List.mem_cons_of_mem _ mem)
    have hy := vy y (by simp)
    obtain ⟨a,ha,mem,code,cover⟩ := ih vy good.1
    rw [after,code,turn ha hy]
    split
    · rename_i same
      obtain ⟨rfl,_⟩ := same
      refine ⟨a,ha,List.mem_cons_of_mem _ mem,rfl,?_⟩
      intro i hi past now
      by_cases eq : i=x
      · exact Or.inl eq
      have seen := (List.mem_cons.mp past).resolve_left eq
      exact cover _ hi seen (survivor good.1 vy hi hx eq eq seen now).2.2
    · rename_i no
      refine ⟨y,hy,by simp,rfl,?_⟩
      intro i hi past now
      by_cases eq : i=x
      · exact Or.inl eq
      by_cases e : i=y
      · exact Or.inr e
      have seen := (List.mem_cons.mp past).resolve_left eq
      obtain ⟨rank,xy,old⟩ := survivor good.1 vy hi hx e eq seen now
      have ia := (cover _ hi seen old).resolve_left e
      exact False.elim (no ⟨xy,promise rank a y ha hy (by omega)⟩)

theorem correctListener (promise : permits n r keep) : correct n r (listener n keep) := by
  intro h v ok i hi legal
  cases h with
  | nil => simp [after,listener]
  | cons x t =>
    have hx := v x (by simp)
    obtain ⟨a,ha,mem,code,cover⟩ := representation promise t v ok
    rw [code,table ha hx]
    constructor
    · rintro ⟨ia,ix⟩ old
      exact ia ((cover i hi old legal).resolve_left ix)
    · intro fresh
      exact ⟨fun e => fresh (e.symm ▸ mem),fun e => fresh (by simp [e])⟩
end Trust

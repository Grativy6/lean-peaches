import FalseRows
import Warnings

namespace Window.FalseRows
open Window.K Window.Warning

-- A count has a unique row index once at least one swap is available.
theorem increases {k : ℕ} (hk : 0<k) : StrictMono (fun n => ways n k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases k with
  | zero => omega
  | succ k =>
    rw [ways]
    exact Nat.lt_add_of_pos_right (positive n k)

-- Of the candidates with this answer, the original row is the only
-- possible hit. This chooses the modulus after the candidate is known.
theorem isolate {k : ℕ} (hk : 0<k) (n y : ℕ)
    (same : ways n k % (2*ways n k) = ways y k % (2*ways n k))
    (hit : Extra y k) : y=n := by
  have hp := positive n k
  have below : ways n k < 2*ways n k := by omega
  rcases lt_trichotomy (ways y k) (ways n k) with l|e|l
  · rw [Nat.mod_eq_of_lt below, Nat.mod_eq_of_lt (l.trans below)] at same
    exact (l.ne same.symm).elim
  · exact (increases hk).injective e
  · obtain ⟨_,p,h⟩ := (power_iff y k).mp hit
    exact (fails l same p h).elim

theorem row_isolates {k : ℕ} (hk : 0<k) (n y : ℕ)
    (same : n % (k.factorial*(2*ways n k)) = y % (k.factorial*(2*ways n k)))
    (hit : Extra y k) : y=n :=
  isolate hk n y (period _ _ _ _ same) hit

def compatible (k m n y : ℕ) :=
  n%m=y%m ∧ ways n k%m=ways y k%m

def certifies (k n : ℕ) (p : ℕ → Prop) :=
  ∃ m : ℕ, 0<m ∧ ∀ y, compatible k m n y → p y

theorem rejects {k : ℕ} (hk : 0<k) (n : ℕ) :
    certifies k n (fun y => ¬Extra y k) ↔ ¬Extra n k := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h n ⟨rfl,rfl⟩
  · intro no
    refine ⟨2*ways n k, Nat.mul_pos (by decide) (positive n k), ?_⟩
    intro y c yes
    exact no (isolate hk n y c.2 yes ▸ yes)

theorem never {k : ℕ} (hk : 0<k) (n : ℕ) :
    ¬ certifies k n (fun y => Extra y k) := by
  rintro ⟨m,hm,h⟩
  obtain ⟨_,a,b,_,np⟩ := copy hk hm n 0
  obtain ⟨_,p,hp⟩ := (power_iff _ _).mp (h _ ⟨a,b⟩)
  exact np p hp

-- A question can depend on every earlier reply. The successor coding
-- excludes modulus zero, which would disclose the entire input.
inductive Plan where
  | done : Bool → Plan
  | ask : ℕ → (ℕ → ℕ → Plan) → Plan

def run (k n : ℕ) : Plan → Bool
  | .done a => a
  | .ask i f => run k n (f (n%(i+1)) (ways n k%(i+1)))

theorem run_local (k n : ℕ) (p : Plan) :
    certifies k n (fun y => run k n p = run k y p) := by
  induction p with
  | done a => exact ⟨1,by decide,fun _ _ => rfl⟩
  | ask i f ih =>
    obtain ⟨m,hm,h⟩ := ih (n%(i+1)) (ways n k%(i+1))
    refine ⟨(i+1)*m,Nat.mul_pos (by omega) hm,?_⟩
    intro y z
    have a : n%(i+1) = y%(i+1) := Nat.ModEq.of_dvd (dvd_mul_right _ _) z.1
    have b : ways n k%(i+1) = ways y k%(i+1) := Nat.ModEq.of_dvd (dvd_mul_right _ _) z.2
    rw [run,run,←a,←b]
    exact h _ ⟨Nat.ModEq.of_dvd (dvd_mul_left _ _) z.1,Nat.ModEq.of_dvd (dvd_mul_left _ _) z.2⟩

theorem mimic {k : ℕ} (hk : 0<k) (n N : ℕ) (p : Plan) :
    ∃ y, N≤y ∧ run k n p = run k y p ∧ (∀ b, ways y k≠2^b) := by
  obtain ⟨m,hm,h⟩ := run_local k n p
  obtain ⟨lo,a,b,_,np⟩ := copy hk hm n N
  exact ⟨_,by exact le_trans (by omega) lo,h _ ⟨a,b⟩,np⟩

theorem silence {k : ℕ} (hk : 0<k) (p : Plan)
    (sound : ∀ n, run k n p = true → Extra n k) (n : ℕ) :
    run k n p = false := by
  obtain ⟨y,_,h,bad⟩ := mimic hk n 0 p
  rw [h]
  cases e : run k y p with
  | false => rfl
  | true =>
    obtain ⟨_,b,a⟩ := (power_iff _ _).mp (sound y e)
    exact (bad b a).elim

end Window.FalseRows

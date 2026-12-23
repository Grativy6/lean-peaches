import TheRun
namespace Window.Turn

-- A generalized mask formed from aligned power-of-two blocks.
def blocks (z : ℕ) : List ℕ → ℕ
  | [] => z
  | j::js => ones z j &&& (blocks z js >>> (2^j))

def span : List ℕ → ℕ
  | [] => 1
  | j::js => 2^j + span js

def Run (z r i : ℕ) := ∀ t<r, z.testBit (i+t)=true

theorem blocks_iff (z : ℕ) (js : List ℕ) (i : ℕ) :
    (blocks z js).testBit i=true ↔ Run z (span js) i := by
  induction js generalizing i with
  | nil => simp [blocks,span,Run]
  | cons j js ih =>
    rw [blocks,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,ones_iff,ih,span]
    constructor
    · rintro ⟨l,r⟩ t hi
      by_cases low : t<2^j
      · exact l t low
      · have p := r (t-2^j) (by omega)
        rwa [show 2^j+i+(t-2^j)=i+t by omega] at p
    · intro h
      exact ⟨fun t l => h t (by omega),fun t l => by
        rw [show 2^j+i+t=i+(2^j+t) by omega]
        exact h _ (by omega)⟩

def UniqueLongest (z r i : ℕ) :=
  (∀ u, Run z r u ↔ u=i) ∧ (∀ u, ¬Run z (r+1) u)

theorem single {z i : ℕ} {js : List ℕ} (eq : blocks z js=1 <<< i) :
    UniqueLongest z (span js) i := by
  have h (u : ℕ) : Run z (span js) u ↔ u=i := by
    rw [←blocks_iff,eq,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]
  refine ⟨h,fun u a => ?_⟩
  have x := (h u).mp (fun j l => a j (by omega))
  have y := (h (u+1)).mp (by
    intro j l
    rw [Nat.add_assoc]
    exact a _ (by omega))
  omega

-- 16 + 8 + 2 + 1 and 16 + 8 + 2 + 1 + 1.
def mask0 := [4,3,1]
def mask1 := [4,3,1,0]

theorem widths : span mask0=27 ∧ span mask1=28 := by decide

end Window.Turn

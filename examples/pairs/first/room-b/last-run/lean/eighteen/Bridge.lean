import ScanBlock
noncomputable section
namespace Window.Hundred
open Window.K Window.Warning Window.Exponents Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

variable {s : List Panel} {g : Panel}

def legal (k : ℕ) (s : List Panel) := ∀ v∈s, Sound k v

theorem empty (k : ℕ) : legal k [] := by simp [legal]

theorem include_one (head : Sound k g) (tail : legal k s) :
    legal k (g::s) := by
  intro h mem
  rcases List.mem_cons.mp mem with rfl|other
  · exact head
  exact tail _ other

theorem all_pass (ok : legal k s) (periods : fitsPeriod s m=true)
    (pass : Observed k m b) : allSee s (b%m)=true := by
  exact List.all_eq_true.mpr fun v mem =>
    hit_test (ok v mem) (of_decide_eq_true (List.all_eq_true.mp periods _ mem)) pass

def rejects (s : List Panel) (m f : ℕ) (seeds : List ℕ) :=
  seeds.all fun r => (List.range (f-1)).all fun i => !(allSee s (r+m*(i+1)))

/-- Reuse for an arbitrary allowance and list of labels. -/
def limits (k m : ℕ) (seeds : List ℕ) :=
  ∀ b : ℕ, Observed k m b → b%m ∈ seeds

theorem extend {seeds : List ℕ}
    (first : limits k m seeds) (pm : 0<m) (pf : 0<d)
    (ok : legal k s) (periods : fitsPeriod s (m*d)=true)
    (new : rejects s m d seeds=true) :
    limits k (m*d) seeds := by
  intro b obs
  let t := b%(m*d)
  have r : t%m∈seeds := by
    rw [show t%m=b%m from Nat.mod_mul_right_mod ..]
    exact first b (project (dvd_mul_right _ _) obs)
  have size : t<m*d := Nat.mod_lt _ (Nat.mul_pos pm pf)
  have bound : t/m<d := (Nat.div_lt_iff_lt_mul pm).mpr (by rwa [mul_comm])
  by_cases z : t/m=0
  · have eq := Nat.mod_add_div t m
    rw [z,mul_zero,add_zero] at eq
    rw [eq] at r
    exact r
  have nz : 1≤t/m := Nat.pos_of_ne_zero z
  have lt : t/m-1<d-1 := by
    generalize t/m=j at nz bound ⊢
    omega
  have rt := List.all_eq_true.mp new (t%m) r
  have bad := List.all_eq_true.mp rt (t/m-1) (List.mem_range.mpr lt)
  have win : allSee s t=true := all_pass ok periods obs
  rw [Nat.sub_add_cancel nz,Nat.mod_add_div,win] at bad
  contradiction

theorem carry (first : Tight m) (pm : 0<m) (pf : 0<d)
    (ok : legal 16 s) (dest : m*d=N)
    (periods : fitsPeriod s (m*d)=true) (new : rejects s m d initial=true) :
    Tight N := by
  subst N
  have small : limits 16 m initial := fun b matchB => starts.mpr (first b matchB)
  exact fun _ obs => starts.mp (extend small pm pf ok periods new _ obs)

end Window.Hundred

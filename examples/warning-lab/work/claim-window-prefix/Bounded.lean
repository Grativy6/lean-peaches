import PrimeStep
import AtHundred
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

open Window.Hundred
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 32768
variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}

def Forces (Q m : ℕ) := ∀ ⦃n b⦄, Fits Q 16 n b → original (b%m)
def From (Q m N : ℕ) :=
  ∀ ⦃n b⦄, Fits Q 16 n b → original (b%m) → original (b%N)

theorem upper (h : Forces Q m) (le : Q≤z) : Forces z m :=
  fun _ _ pass => h (fits_mono pass le)

theorem via (h : Forces Q m) (step : From Q m N) : Forces Q N :=
  fun _ _ pass => step pass (h pass)

theorem smaller (h : Forces Q N) (big : 32<m) (dv : m∣N) : Forces Q m := by
  intro n b eq
  have v := h eq
  have small : b%N<m := by unfold original at v;omega
  rw [←Nat.mod_mod_of_dvd b dv,Nat.mod_eq_of_lt small]
  exact v

def within (Q : ℕ) (gs : List Meter) := gs.all fun g => decide (g.q≤Q)

theorem measured {gs : List Meter} (safe : Safe k gs) (cap : within Q gs=true)
    (loops : aligned m gs=true) (pass : Fits Q k n b) :
    reads gs (b%m) = true := by
  apply List.all_eq_true.mpr
  intro v h
  have u := safe v h
  have d : v.d ∣ m := of_decide_eq_true (List.all_eq_true.mp loops _ h)
  rw [Pass,Nat.mod_mod_of_dvd _ d]
  exact u.admitRow n b (pass u.prime u.high (of_decide_eq_true (List.all_eq_true.mp cap _ h)))

def affordable (Q : ℕ) (s : List Panel) := s.all fun v => decide (v.q≤Q)

theorem panels {s : List Panel} (safe : legal k s) (cap : affordable Q s=true)
    (loops : fitsPeriod s m=true) (pass : Fits Q k n b) :
    allSee s (b%m) = true := by
  apply List.all_eq_true.mpr
  intro v h
  have u := safe _ h
  have d : v.d ∣ m := of_decide_eq_true (List.all_eq_true.mp loops _ h)
  have y := (Window.Inside.row_digit u.prime (Nat.mod_modEq n v.q) u.high).trans
    ((pass u.prime u.high (of_decide_eq_true (List.all_eq_true.mp cap _ h))).trans (shift u.loop b))
  rw [see,Nat.mod_mod_of_dvd _ d,←show ways (n%v.q) k%v.q=2^(b%v.d)%v.q from y]
  exact u.direct _ (Nat.mod_lt n u.prime.pos)

def rejectsExcept (m f : ℕ) (read : ℕ → Bool) (extras : List ℕ) :=
  initial.all fun r => (List.range (f-1)).all fun i =>
    !read (r+m*(i+1)) || extras.contains (r+m*(i+1))

theorem candidates {test : ℕ → Bool} {extras : List ℕ}
    (pm : 0<m) (pf : 0<f) (dest : m*f=N) (old : original (b%m))
    (read : test (b%N)=true)
    (exclude : rejectsExcept m f test extras=true) :
    original (b%N) ∨ b%N ∈ extras := by
  subst N
  let t := b%(m*f)
  have h : t%m=b%m := Nat.mod_mul_right_mod ..
  rw [←h] at old
  have size : t<m*f := Nat.mod_lt _ (Nat.mul_pos pm pf)
  have bound : t/m<f := (Nat.div_lt_iff_lt_mul pm).mpr (by rwa [mul_comm])
  by_cases z : t/m=0
  · have eq := Nat.mod_add_div t m
    rw [z,mul_zero,add_zero] at eq
    rw [eq] at old
    exact Or.inl old
  have nz : 1≤t/m := Nat.pos_of_ne_zero z
  have lt : t/m-1<f-1 := by generalize t/m=j at nz bound ⊢;omega
  have a := List.all_eq_true.mp exclude _ (starts.mpr old)
  have v := List.all_eq_true.mp a (t/m-1) (List.mem_range.mpr lt)
  rw [Nat.sub_add_cancel nz,Nat.mod_add_div] at v
  change test t=true at read
  right
  simpa only [read,Bool.not_true,Bool.false_or,List.contains_iff_mem] using v

theorem reject_all {test : ℕ → Bool}
    (pm : 0<m) (pf : 0<f) (dest : m*f=N) (old : original (b%m))
    (read : test (b%N)=true)
    (exclude : (initial.all fun r => (List.range (f-1)).all fun i =>
       !test (r+m*(i+1)))=true) :
    original (b%N) := by
  have h : rejectsExcept m f test []=true := by
    apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    rw [Bool.or_eq_true];exact .inl (List.all_eq_true.mp (List.all_eq_true.mp exclude x hx) y hy)
  exact (candidates pm pf dest old read h).resolve_right List.not_mem_nil

theorem meter_step {s : List Meter}
    (pm : 0<m) (pf : 0<f) (dest : m*f=N) (ok : Safe 16 s)
    (cap : within Q s=true) (loop : aligned N s=true) (no : adds m f s=true) :
    From Q m N := by
  intro n b pass old
  exact reject_all (test:=reads s) pm pf dest old (measured ok cap loop pass) no

theorem panel_step {s : List Panel}
    (pm : 0<m) (pf : 0<f) (dest : m*f=N) (ok : legal 16 s)
    (cap : affordable Q s=true) (loop : fitsPeriod s N=true)
    (no : rejects s m f initial=true) : From Q m N := by
  intro n b pass old
  exact reject_all (test:=allSee s) pm pf dest old (panels ok cap loop pass) no

end Window.Prefix

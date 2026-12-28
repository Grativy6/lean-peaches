import EveryMenu
open Window.K Window.Warning Window.Menu
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000
set_option Elab.async false

namespace MeterReturn

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def allMap (f : (Nat → Nat) → Prop) := ∀ p, f p
def someN (f : Nat → Prop) := ∃ i, f i
def someMap (f : (Nat → Nat) → Prop) := ∃ p, f p
def plusN (a b : Nat) := a+b
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def menus (P : List Nat → Prop) := ∀ ms, P ms
def valid (ms : List Nat) := Panel ms.toFinset
def actual := Realizes
def linked (ms : List Nat) := Matches ms.toFinset
def freshRead (ms : List Nat) := Passes ms.toFinset
def twice (k : Nat) := 2*k
def price3 (n : Nat) := ways n 3
def power6 (d : Nat) := (6:Nat)^d
def agree6 (d i j : Nat) := i ≡ j [MOD 6^d]
def trace6 (f : Nat → Nat) := History 6 3 (2^9) (fun d => 6*f d)

def PanelLaw : Prop :=
menus (fun ms => implies (valid ms) (allN (fun k =>
  iffP (allN (fun b => implies (leN (twice k) b)
    (iffP (linked ms k b) (actual k b)))) (leN k 1))))

def FreshLaw : Prop :=
menus (fun ms => implies (valid ms) (allN (fun k =>
  iffP (allN (fun b => implies (leN (twice k) b)
    (iffP (freshRead ms k b) (actual k b)))) (leN k 1))))

def Decoy : List Nat → Nat → Nat → Prop :=
fun ms k b => both (linked ms k b) (negP (actual k b))

def SlidingLaw : Prop :=
menus (fun ms => implies (valid ms) (allN (fun k => implies (leN 2 k)
  (someN (fun t => both (ltN 0 t) (someN (fun r => allN (fun j =>
    someN (fun i => both (leN i r)
      (Decoy ms k (plusN k (timesN t (plusN j (timesN k i))))))))))))))

def ExactAt : Nat → Nat → Prop :=
fun r d => allN (fun i => allN (fun j => iffP
    (agree6 d (price3 (timesN r i)) (price3 (timesN r j))) (agree6 d i j)))

def ValidStep : Nat → Prop :=
fun r => someN (fun a => both (eqN r (timesN 6 a))
  (either (agree6 1 a 1) (agree6 1 a 5)))

def GridLaw : Prop :=
allN (fun r => both (iffP (ExactAt r 1) (ValidStep r))
  (iffP (allN (fun d => ExactAt r d)) (ValidStep r)))

def Allowed : Nat → (Nat → Nat) → Prop :=
fun y f => both (ltN 0 (f 0)) (both
  (allN (fun i => ltN (f i) (f (nextN i))))
  (allN (fun d => agree6 d (price3 (timesN 6 (f d))) y)))

def Earliest : Nat → (Nat → Nat) → Prop :=
fun y f => both (Allowed y f) (allMap (fun g => implies (Allowed y g)
  (allN (fun d => leN (f d) (g d)))))

def Size : Nat → Nat :=
fun n => plusN (timesN 5 n) 1

def Limit : Nat → Nat :=
fun d => timesN 6 (power6 d)

def EarliestLaw : Prop :=
allN (fun y => someMap (fun f => both (Earliest y f)
  (allN (fun d => leN (Size (f d)) (Limit d)))))

def SharpLaw : Prop :=
allN (fun d => someN (fun y => allMap (fun f => implies (Allowed y f)
   (leN (Limit d) (Size (f d))))))

def FirstLaw : Prop :=
both (negP (actual 3 9)) (someMap (fun f => both (Earliest 512 f)
  (both (trace6 f) (both (eqN (f 1) 5) (both (eqN (f 2) 23) (eqN (f 3) 239))))))

def Band : Nat → Nat → Prop :=
fun d n => both (leN (plusN (power6 d) 4) (timesN 5 n))
  (leN (Size n) (Limit d))

def DecodeLaw : Prop :=
allN (fun y => allMap (fun f => implies (Earliest y f)
  (allN (fun d => allN (fun u => iffP (eqN (f d) u)
    (both (Band d u) (agree6 d (price3 (timesN 6 u)) y)))))))

theorem panel_law : PanelLaw := by
  intro ms p k
  exact Window.Menu.exact_panel p k

theorem fresh_law : FreshLaw := by
  intro ms p k
  exact Window.Menu.exact_fresh p k

-- The original last-hit result supplies a uniform delay. The other
-- implementation gives an explicit length by comparing adjacent exponents.
theorem sliding_law : SlidingLaw := by
  intro ms p k hk
  have K : 2 ≤ k := hk
  let B := ms.toFinset
  have P : Panel B := p
  obtain ⟨t,T,along⟩ := Window.Menu.progression (by omega : 0 < k)
    (by have := P.big; omega : 0 < product B) le_rfl (saturated k k le_rfl)
  obtain ⟨r,beyond⟩ := Window.Menu.past_all K
  refine ⟨t,T,r,fun j => ⟨r,le_rfl,?_,?_⟩⟩
  · obtain ⟨f,H,_⟩ := along (j+k*r) (fun _ => 0)
    exact ⟨f,fun _ h => H.project (divides h)⟩
  · have h : r ≤ k*r := Nat.le_mul_of_pos_left _ (by omega)
    have e : j+k*r ≤ t*(j+k*r) := Nat.le_mul_of_pos_left _ T
    exact beyond (k+t*(j+k*r)) (by omega)

private def meter (n : ℕ) := ways (6*n) 3

private theorem image (n : ℕ) : meter n = 36*n^3 + 5*n + 1 := by
  have h := cubic (6*n)
  unfold meter
  cases n with
  | zero => rfl
  | succ i =>
    rw [show 6*(i+1)-1 = 6*i+5 by omega] at h
    nlinarith only [h]

private theorem faithful (d a b : ℕ) :
    meter a ≡ meter b [MOD 6^d] ↔ a ≡ b [MOD 6^d] := by
  let c := 5 + (6*(a*a+a*b+b*b))*6
  have cp : Nat.Coprime 6 c :=
    (Nat.coprime_add_mul_right_right 6 5 _).mpr (by decide)
  have e : (meter b:ℤ) - meter a = ↑(c*b : ℕ) - ↑(c*a : ℕ) := by
    rw [image,image]
    unfold c
    push_cast
    ring
  have same : meter a ≡ meter b [MOD 6^d] ↔ c*a ≡ c*b [MOD 6^d] := by
    rw [Nat.modEq_iff_dvd,Nat.modEq_iff_dvd,e]
  exact same.trans ⟨Nat.ModEq.cancel_left_of_coprime (cp.pow_left d), fun h => h.mul_left c⟩

private theorem grid_at (a d i j : ℕ) :
    agree6 d (price3 (6*a*i)) (price3 (6*a*j)) ↔ a*i ≡ a*j [MOD 6^d] := by
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact faithful d _ _

private theorem necessary (r : ℕ) (E : ExactAt r 1) : ValidStep r := by
  have x := (E 6 0).mpr (by unfold agree6; decide)
  change agree6 1 (price3 (r*6)) (price3 (r*0)) at x
  rw [Nat.mul_comm r 6, Nat.mul_zero] at x
  have A : r ≡ 0 [MOD 6] := (faithful 1 r 0).mp x
  obtain ⟨a,ha⟩ := Nat.modEq_zero_iff_dvd.mp A
  subst r
  have reject : ∀ i : ℕ, i % 6 ≠ 0 → a*i % 6 ≠ 0 := by
    intro i bad h
    apply bad
    have l : a*i ≡ a*0 [MOD 6^1] := by
      rw [Nat.mul_zero]
      exact h
    exact (E i 0).mp ((grid_at a 1 i 0).mpr l)
  have p := reject 2 (by decide)
  have q := reject 3 (by decide)
  rw [Nat.mul_mod] at p q
  refine ⟨a,rfl,?_⟩
  change a % 6 = 1 ∨ a % 6 = 5
  change a%6 * 2 % 6 ≠ 0 at p
  change a%6 * 3 % 6 ≠ 0 at q
  omega

private theorem always (r : ℕ) (e : ValidStep r) (d : ℕ) : ExactAt r d := by
  obtain ⟨a,h,p⟩ := e
  change r = 6*a at h
  subst r
  have cp : Nat.Coprime 6 a := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec]
    change a % 6 = 1 ∨ a % 6 = 5 at p
    rcases p with p|p <;> rw [p] <;> decide
  intro i j
  exact (grid_at a d i j).trans
    ⟨Nat.ModEq.cancel_left_of_coprime (cp.pow_left d),fun v => v.mul_left a⟩

theorem grid_law : GridLaw := by
  intro r
  exact ⟨⟨necessary r, fun e => always r e 1⟩,
    fun e => necessary r (e 1), always r⟩

-- In each block of one full period every ending occurs exactly once.
private theorem covering (e u y : ℕ) :
    ∃ v, (u<v ∧ v≤u+6^e) ∧ meter v ≡ y [MOD 6^e] := by
  have p : 0 < 6^e := by positivity
  let read : Fin (6^e) → Fin (6^e) := fun i =>
    ⟨meter (u+1+i.val)%6^e, Nat.mod_lt _ p⟩
  have inj : Function.Injective read := by
    intro i j eq
    have h := (faithful e (u+1+i.val) (u+1+j.val)).mp (congrArg Fin.val eq)
    have h1 := h.le_of_lt_add (by omega)
    have h2 := h.symm.le_of_lt_add (by omega)
    apply Fin.ext
    omega
  obtain ⟨i,E⟩ := Finite.surjective_of_injective inj ⟨y%6^e,Nat.mod_lt _ p⟩
  exact ⟨u+1+i.val, by omega, congrArg Fin.val E⟩

private noncomputable def run (y : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => Classical.choose (covering (d+1) (run y d) y)

private theorem pace (y d : ℕ) :
    (run y d < run y (d+1) ∧ run y (d+1) ≤ run y d + 6^(d+1)) ∧
    meter (run y (d+1)) ≡ y [MOD 6^(d+1)] := by
  simp only [run]
  exact Classical.choose_spec (covering (d+1) (run y d) y)

private theorem works (y : ℕ) : Allowed y (run y) := by
  refine ⟨by unfold ltN;rw [run];decide,fun i => (pace y i).1.1,fun d => ?_⟩
  change meter (run y d) ≡ y [MOD 6^d]
  cases d with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ i => exact (pace y i).2

private theorem ties {f g : ℕ → ℕ} {y : ℕ} (A : Allowed y f) (B : Allowed y g) (d : ℕ) :
    f d ≡ g d [MOD 6^d] :=
  (faithful d _ _).mp (Nat.ModEq.trans (A.2.2 d) (Nat.ModEq.symm (B.2.2 d)))

private theorem least (y : ℕ) : Earliest y (run y) := by
  refine ⟨works y,fun g G d => ?_⟩
  change run y d ≤ g d
  induction d with
  | zero => rw [run]; exact G.1
  | succ d ih =>
    have closer : g d < g (d+1) := G.2.1 d
    have rp := (pace y d).1
    exact (ties (works y) G (d+1)).le_of_lt_add (by omega)

private def roof : ℕ → ℕ
  | 0 => 1
  | d+1 => roof d + 6^(d+1)

private theorem roof_size (d : ℕ) : 5*roof d+1 = 6*6^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [roof,pow_succ];omega

private theorem upper (y d : ℕ) : run y d ≤ roof d := by
  induction d with
  | zero => rw [run,roof]
  | succ d ih =>
    rw [roof]
    exact (pace y d).1.2.trans (Nat.add_le_add_right ih _)

theorem earliest_law : EarliestLaw := by
  intro y
  refine ⟨run y,least y,fun d => ?_⟩
  change 5*run y d+1 ≤ 6*6^d
  have u := upper y d
  have v := roof_size d
  omega

private theorem earlier {y : ℕ} {f : ℕ → ℕ} (A : Allowed y f) {i j : ℕ} (h : i ≤ j) :
    f j ≡ f i [MOD 6^i] := by
  have p : meter (f j) ≡ y [MOD 6^j] := A.2.2 j
  exact (faithful i _ _).mp ((p.of_dvd (Nat.pow_dvd_pow 6 h)).trans (Nat.ModEq.symm (A.2.2 i)))

private theorem lower {y : ℕ} {f : ℕ → ℕ} (A : Allowed y f)
    (d : ℕ) (E : f d ≡ roof d [MOD 6^d]) : roof d ≤ f d := by
  induction d with
  | zero => rw [roof]; exact A.1
  | succ d ih =>
    have eq : roof (d+1) ≡ roof d [MOD 6^(d+1)] := by
      rw [roof]
      exact Nat.modEq_iff_dvd.mpr (by push_cast; exact ⟨-1,by ring⟩)
    have h := E.trans eq
    have old := ih ((earlier A (Nat.le_succ d)).symm.trans
      (h.of_dvd (Nat.pow_dvd_pow 6 (Nat.le_succ d))))
    have step : f d < f (d+1) := A.2.1 d
    rw [roof]
    exact h.symm.add_le_of_lt (old.trans_lt step)

theorem sharp_law : SharpLaw := by
  intro d
  refine ⟨meter (roof d),fun f F => ?_⟩
  have L := lower F d ((faithful d _ _).mp (F.2.2 d))
  change 6*6^d ≤ 5*f d+1
  have e := roof_size d
  omega

private theorem linkedSix {f : ℕ → ℕ} (A : Allowed 512 f) : trace6 f := by
  have mono : StrictMono f := strictMono_nat_of_lt_succ (fun i => A.2.1 i)
  refine ⟨fun d => ?_,fun i j h => Nat.mul_lt_mul_of_pos_left (mono h) (by decide),?_,A.2.2⟩
  · have h : 0 < f d := Nat.lt_of_lt_of_le A.1 (mono.monotone (Nat.zero_le d))
    change 3 < 6*f d
    omega
  · intro i j h
    exact (earlier A h).mul_left 6

private theorem sample {f : ℕ → ℕ} (A : Allowed 512 f)
    (d u : ℕ) (C : (along (6*u) 3).2 % 6^d = 512 % 6^d) :
    f d % 6^d = u % 6^d := by
  rw [along_exact] at C
  exact (faithful d _ _).mp (Nat.ModEq.trans (A.2.2 d) (Nat.ModEq.symm C))

theorem first_law : FirstLaw := by
  let f := run 512
  have F : Allowed 512 f := works _
  have h1 : f 1 % 6 = 5 := sample F 1 5 (by decide +kernel)
  have h2 : f 2 % 36 = 23 := sample F 2 23 (by decide +kernel)
  have h3 : f 3 % 216 = 23 := sample F 3 239 (by decide +kernel)
  have u : f 1 ≤ 7 := upper 512 1
  have v : f 2 ≤ 43 := upper 512 2
  have w : f 3 ≤ 259 := upper 512 3
  have g : f 2 < f 3 := F.2.1 2
  refine ⟨?_,f,least _,linkedSix F,?_,?_,?_⟩
  · rintro ⟨n,_,E⟩
    change ways n 3 = 512 at E
    rcases le_or_gt n 14 with small|big
    · have := (ways_mono_runs 3 n 14 small).trans (by decide : ways 14 3 ≤ 470)
      omega
    · have := (show 576 ≤ ways 15 3 by decide).trans (ways_mono_runs 3 15 n big)
      omega
  all_goals unfold eqN;omega

-- A full interval of possible earliest slots. Its width is exactly 6^d.
theorem decode_law : DecodeLaw := by
  intro y f F d u
  have lo : 6^d + 4 ≤ 5*f d := by
    induction d with
    | zero =>
      have h : 0 < f 0 := F.1.1
      omega
    | succ d ih =>
      have step := (earlier F.1 (Nat.le_succ d)).symm.add_le_of_lt (F.1.2.1 d)
      change f d + 6^d ≤ f (d+1) at step
      rw [pow_succ]
      omega
  have hi : 5*f d+1 ≤ 6*6^d := by
    have e : f d ≤ run y d := F.2 _ (works y) d
    have h := upper y d
    have w := roof_size d
    omega
  constructor
  · intro e
    change f d=u at e
    subst u
    exact ⟨⟨lo,hi⟩,F.1.2.2 d⟩
  · rintro ⟨⟨p,q⟩,w⟩
    change 6^d + 4 ≤ 5*u at p
    change 5*u+1 ≤ 6*6^d at q
    have H := (faithful d (f d) u).mp
      (Nat.ModEq.trans (F.1.2.2 d) (Nat.ModEq.symm w))
    exact Nat.le_antisymm (H.le_of_lt_add (by omega)) (H.symm.le_of_lt_add (by omega))

end MeterReturn

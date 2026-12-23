import Only
namespace Window.Live
open Window.Warning Window.Warning.Lift Window.K

variable {α : Type}

def Distinguishes (see : ℕ → α) (k : ℕ) :=
  ∀ x, k+1≤x → x≤2*k+1 → ∀ y, k+1≤y → y≤2*k+1 → see x=see y → x=y

-- An arbitrary display may be computed from the entire parity record.
def FromParity (see : ℕ → α) (k : ℕ) :=
  ∀ x y, Trace k 1 x = Trace k 1 y → see x=see y

theorem essential {see : ℕ → α} {k : ℕ} (hk : 0<k) (view : FromParity see k)
    (ok : Predict see k (k+1) 2) : Distinguishes see k := by
  obtain ⟨save,good⟩ := (join_iff _ _ _ _).mp ok
  intro x lo a y le b same
  by_contra ne
  let z := y+stride k
  have p := (stride_bounds hk).1
  have yz : 2*k+1<z := by unfold z;omega
  have e : see y=see z := view _ _ ((parity_phase hk y z).mpr (Nat.add_mod_right _ _).symm)
  have ij : save x≠save y := by
    intro eq
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact separate hk lt a (halfway k) (good _ lo _ le same eq)
    · exact separate hk gt b (halfway k) (good _ le _ lo same.symm eq.symm)
  have iz : save x≠save z := fun eq =>
    separate hk (a.trans_lt yz) a (halfway k) (good _ lo _ (by omega) (same.trans e) eq)
  have jz : save y≠save z := fun eq =>
    separate hk (b.trans_lt yz) b (halfway k) (good _ le _ (by omega) e eq)
  omega

-- One bit says whether the current row is at or before halfway.
-- For a query at offset t, the only possible live start is 2k+1-t.
def flag (k n : ℕ) : Fin 2 := if n≤2*k+1 then 1 else 0

def reader (see : ℕ → α) (k : ℕ) (p : α) (f : Fin 2) (t : ℕ) :=
  f=1 ∧ t≤k ∧ p=see (2*k+1-t)

theorem read_exact {see : ℕ → α} {k : ℕ} (only : Only k)
    (test : Distinguishes see k) (n : ℕ) (hn : k+1≤n) (t : ℕ) :
    reader see k (see n) (flag k n) t ↔ Extra (n+t) k := by
  constructor
  · rintro ⟨bit,lt,r⟩
    have live : n≤2*k+1 := by
      by_contra bad
      rw [flag,ite_eq_right bad] at bit
      contradiction
    have e := test n hn live _ (by omega) (by omega) r
    rw [show n+t=2*k+1 by omega]
    exact halfway k
  · intro hit
    have e := only _ hit
    exact ⟨ite_eq_left (by omega : n≤2*k+1),by omega,by rw [show 2*k+1-t=n by omega]⟩

theorem inspect {see : ℕ → α} {k : ℕ} (hk : 0<k) (view : FromParity see k) :
    Predict see k (k+1) 2 ↔ Only k ∧ Distinguishes see k := by
  constructor
  · exact fun ok => ⟨(one_private hk).mp (transfer view ok),essential hk view ok⟩
  · rintro ⟨only,sep⟩
    exact ⟨flag k,reader see k,read_exact only sep⟩

-- Any fixed list of taps, including repeats and offsets beyond a period.
def taps {s : ℕ} (k : ℕ) (probe : Fin s → ℕ) (n : ℕ) (i : Fin s) :=
  Trace k 1 n (probe i)

theorem fixed_iff {k s : ℕ} (hk : 0<k) (probe : Fin s → ℕ) :
    Predict (taps k probe) k (k+1) 2 ↔ Only k ∧ Distinguishes (taps k probe) k :=
  inspect hk fun _ _ e => funext fun _ => congrFun e _

end Window.Live

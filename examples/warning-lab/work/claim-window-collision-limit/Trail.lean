import PlayRounds

/-! Which part of an adaptive search has to survive in the receipt? -/
namespace MinimalTrail
open TheSameDraw DrawBatches

/-- A decision tree using single Boolean queries. A batch with no internal
    feedback can also be read one reply at a time in this model. -/
inductive Tree where
  | stop (answer : Nat)
  | ask (draw : Nat) (yes no : Tree)

def run (p : Nat) : Tree → Nat × List Nat
  | .stop n => (n,[])
  | .ask d a b =>
    let z := if pick p d then run p a else run p b
    (z.1,d::z.2)

def Correct (N : Nat) (t : Tree) :=
  ∀ p, p≤N → (run p t).1=p ∧ ∀ d ∈ (run p t).2, d<N

theorem replay {p q : Nat} (t : Tree) (agree : gap (run p t).2 p q) :
    run p t=run q t := by
  induction t with
  | stop n => rfl
  | ask d a b ia ib =>
    have same := agree d (by simp [run])
    by_cases e : pick p d=true
    · have f := same.symm.trans e
      have next : gap (run p a).2 p q := by
        intro j mem
        apply agree j
        simp [run,e,mem]
      simp [run,e,f,ia next]
    · have f : ¬pick q d=true := fun h => e (same.trans h)
      have next : gap (run p b).2 p q := by
        intro j mem
        apply agree j
        simp [run,e,mem]
      simp [run,e,f,ib next]

theorem certificate {N p : Nat} {t : Tree} (ok : Correct N t) (h : p≤N) :
    Checks N p (fun d => d ∈ (run p t).2) := by
  intro q l agree
  have eq := replay (p:=p) (q:=q) t (fun d m => agree d ((ok p h).2 d m) m)
  exact (ok q l).1.symm.trans ((congrArg Prod.fst eq.symm).trans (ok p h).1)

def rim (N p d : Nat) := (0<p ∧ d=p-1) ∨ (p<N ∧ d=p)

theorem minimal {N p : Nat} (h : p≤N) :
    Checks N p (rim N p) ∧ ∀ probe, Checks N p probe → ∀ d, rim N p d → probe d := by
  refine ⟨(boundary_iff h _).mpr ⟨fun l => Or.inl ⟨l,rfl⟩,fun u => Or.inr ⟨u,rfl⟩⟩,?_⟩
  intro probe check d edge
  have e := (boundary_iff h _).mp check
  rcases edge with ⟨l,rfl⟩|⟨u,rfl⟩
  · exact e.1 l
  · exact e.2 u

theorem inevitable {N p : Nat} {t : Tree} (ok : Correct N t) (h : p≤N) :
    ∀ d, rim N p d → d ∈ (run p t).2 := (minimal h).2 _ (certificate ok h)

theorem in_sixty {t : Tree} (ok : Correct 100 t) :
    59 ∈ (run 60 t).2 ∧ 60 ∈ (run 60 t).2 :=
  (sixty _).mp (certificate ok (by decide))

/-- The actual schedule from the reader, including clipped or empty batches. -/
def script (N p : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | a, b::bs =>
    let c := capacity bs
    let ds := probes N a c b
    ds ++ script N p (a+votes ds p*c) bs

theorem script_replay {N p q a : Nat} (bs : List Nat)
    (same : MatchOn N (fun d => d ∈ script N p a bs) p q) :
    play N (pick p) a bs = play N (pick q) a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    let c := capacity bs
    let ds := probes N a c b
    have eq : votes ds p=votes ds q := by
      apply (count_suffices _ _ _).mpr
      apply (same_output _ _ _).mpr
      intro d mem
      apply same d ((legal _ _ _ _).2 d mem)
      rw [script]
      exact List.mem_append.mpr (Or.inl mem)
    change play N (pick p) (a+votes ds p*c) bs = play N (pick q) (a+votes ds q*c) bs
    rw [←eq]
    apply ih
    intro d low m
    apply same d low
    rw [script]
    exact List.mem_append.mpr (Or.inr m)

theorem script_certificate {N p : Nat} (h : p≤N) (bs : List Nat) (fits : N+1≤capacity bs) :
    Checks N p (fun d => d ∈ script N p 0 bs) := by
  intro q l agree
  have eq := script_replay bs agree
  rw [recovers h _ fits,recovers l _ fits] at eq
  exact eq.symm

theorem seven_at_sixty :
    script 100 60 0 (List.replicate 7 1)=[63,31,47,55,59,61,60] := by decide

end MinimalTrail

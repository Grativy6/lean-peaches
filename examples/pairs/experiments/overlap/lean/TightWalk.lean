import Verdicts
namespace Shared
open Logbook

-- A tight walk uses only arrows attaining equality on the chosen setting.
inductive Tight (e : Graph) (h : Label) (i : Nat) : Nat → Prop
  | base : Tight e h i i
  | step {x y p q} (prev : Tight e h i x) (edge : (x,y,p,q)∈e)
      (eq : h y+q=h x+p) : Tight e h i y

variable {n i j p q : Nat} {e : Graph} {h g : Label} {r : Report} {w : Sections.Setting}

theorem extract (ok : respects e h) (walk : Route e i j p q)
    (eq : h j+q=h i+p) : Tight e h i j := by
  induction walk with
  | here => exact .base
  | add prev edge ih =>
    have := debit ok prev
    have bound := ok _ _ _ _ edge
    exact .step (ih (by omega)) edge (by omega)

theorem transfer (ok : respects e g) (walk : Tight e h i j) :
    g j+h i≤g i+h j := by
  induction walk with
  | base => omega
  | step _ edge eq ih => have := ok _ _ _ _ edge;omega

def cap (n : Nat) (r : Report) (w : Sections.Setting) :=
  ∀ v, fits r v → Sections.before v n≤Sections.before w n
def floorAt (n : Nat) (r : Report) (w : Sections.Setting) :=
  ∀ v, fits r v → Sections.before w n≤Sections.before v n
def fixes (n : Nat) (r : Report) (w : Sections.Setting) :=
  ∀ v, fits r v → Sections.before v n=Sections.before w n
def paid (n : Nat) (r : Report) (w : Sections.Setting) :=
  Tight (graph n r) (Sections.before w)

theorem upper (ok : located n r) (live : fits r w) :
    cap n r w ↔ paid n r w 0 n := by
  have h := (precise ok _).mp live
  constructor
  · intro bound
    rcases inspect ok with bad|⟨a,b,c⟩
    · exact (rejects h bad).elim
    obtain ⟨_,yes,_,p,q,path,eq⟩ := reduce c
    have u := bound b yes
    have l := debit h path
    simp only [Sections.before] at l
    apply extract h path
    simp only [Sections.before];omega
  · intro path v fitsV
    have := transfer ((precise ok _).mp fitsV) path
    simpa [Sections.before] using this

theorem lower (ok : located n r) (live : fits r w) :
    floorAt n r w ↔ paid n r w n 0 := by
  have h := (precise ok _).mp live
  constructor
  · intro bound
    rcases inspect ok with bad|⟨a,b,c⟩
    · exact (rejects h bad).elim
    obtain ⟨yes,_,⟨p,q,path,eq⟩,_⟩ := reduce c
    have u := bound a yes
    have l := debit h path
    simp only [Sections.before] at l
    apply extract h path
    simp only [Sections.before];omega
  · intro path v fitsV
    have := transfer ((precise ok _).mp fitsV) path
    simpa [Sections.before] using this

theorem total (ok : located n r) (live : fits r w) :
    fixes n r w ↔ paid n r w 0 n ∧ paid n r w n 0 := by
  rw [←upper ok live,←lower ok live]
  exact ⟨fun f => ⟨fun v m => Nat.le_of_eq (f v m),fun v m => Nat.le_of_eq (f v m).symm⟩,
    fun ⟨l,u⟩ v m => Nat.le_antisymm (l v m) (u v m)⟩

-- A bit at each cut. Check a proposed closed set locally.
def stable (e : Graph) (h d : Label) :=
  (∀ x, d x≤1) ∧ ∀ x y a b, (x,y,a,b)∈e → h y+b=h x+a → d y≤d x
def moved (w : Sections.Setting) (d : Label) :=
  switches (fun i => Sections.before w i+d i)

theorem rival (ok : located n r) (live : fits r w) (d : Label)
    (shift : stable (graph n r) (Sections.before w) d) :
    fits r (moved w d) ∧ d 0+Sections.before (moved w d) n=Sections.before w n+d n := by
  have h := (precise ok _).mp live
  have good : respects (graph n r) (fun i => Sections.before w i+d i) := by
    intro x y a b edge
    dsimp only
    have := h _ _ _ _ edge
    have := shift.1 y
    have := shift.2 _ _ _ _ edge
    omega
  refine ⟨model ok good,?_⟩
  simpa only [moved,Sections.before,Nat.zero_add] using real good (Nat.le_refl n)
end Shared

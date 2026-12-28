import Tight
namespace Clues
open TwoCovers ThreeCovers

def design (m d h : Nat) (f : Album) :=
  sole m d 0 f ∧ ∀ i<d, paired m (Keep d f i) ∧ Width m (Keep d f i)=2*h+1
def size (d h : Nat) := 2*(d*h)+1
def owner (m d : Nat) (f : Album) :=
  ∀ j<m, j≠0 → ∃ i<d, f i j=false ∧ ∀ t<d, t≠i → f t j=true

variable {e : Bool} {d h i j s m : Nat} {f : Album}

theorem reserved {p : Mask} (N : 0<m) (A : p 0=true) :
    Width m (away p 0)+1=Width m p := by
  have v : sum m (mark 0)=1 := by rw [at_mark,ite_eq_left N]
  change sum m _ + 1 = sum m _
  refine (congrArg (fun x => sum m (entries (away p 0)) + x) v.symm).trans ?_
  rw [← sum_add]
  apply equal
  intro t _
  by_cases z : t=0
  · subst t;simp [entries,away,A,asN,mark]
  · simp [entries,away,mark,z]

theorem design_iff (e : Bool) (d h s : Nat) (f : Album) :
    leaks e (size d h) d h s 0 f ↔ design (size d h) d h f := by
  constructor
  · intro H
    refine ⟨H.1,fun i I => ⟨together_forced H I,?_⟩⟩
    have eq := (packed H rfl).1 i I
    unfold group at eq
    exact (reserved H.1.1 (remains H.1 i)).symm.trans (by rw [eq])
  · rintro ⟨L,P⟩
    refine ⟨L,fun i I => ?_⟩
    have T := give s (remains L i) (P i I).1 (P i I).2
      (Nat.le_refl (size d h)) (q:=Keep d f i) (fun _ _ x => x)
    cases e
    · exact T.1
    · exact T

theorem assigned (H : leaks e (size d h) d h s 0 f) : owner (size d h) d f := by
  intro j J nz
  have E := (packed H rfl).2 j J
  have A : asN (away whole 0 j)=1 := by simp [away,whole,nz,asN]
  rw [A] at E
  apply Classical.byContradiction
  intro bad
  have zero : sum d (fun i => mass d 0 f i j) ≤ d*0 := by
    apply upper
    intro i I
    cases v : Keep d f i j with
    | false => simp [mass,entries,group,away,asN,v]
    | true => exact (bad ⟨i,I,omitted H.1 J v nz,(keep_iff ..).mp v⟩).elim
  omega

theorem partition (H : leaks e (size d h) d h s 0 f) (I : i<d) (J : j<size d h) :
    f i j = false ↔ group d 0 f i j=true := by
  constructor
  · intro v
    have nz : j≠0 := by
      intro z;subst j
      have := (all_iff ..).mp ((H.1.2 0 H.1.1).mpr rfl) i I
      rw [v] at this;contradiction
    obtain ⟨t,T,X,Z⟩ := assigned H j J nz
    have eq : t=i := by
      by_cases n : t=i
      · exact n
      have := Z i I (Ne.symm n)
      rw [v] at this;contradiction
    subst t
    exact Bool.and_eq_true_iff.mpr ⟨(keep_iff ..).mpr Z,decide_eq_true nz⟩
  · intro h0
    have c := Bool.and_eq_true_iff.mp h0
    exact omitted H.1 J c.1 (of_decide_eq_true c.2)

theorem photo_pairs (H : leaks e (size d h) d h s 0 f) (I : i<d) :
    paired (size d h) (f i) ∧ Width (size d h) (f i)+2*h=size d h := by
  constructor
  · intro t T
    have X := partition H I (show 2*t+1<size d h by omega)
    have Y := partition H I T
    simp only [group,away] at X Y
    rw [together_forced H I t T] at X
    cases a : f i (2*t+1) <;> cases b : f i (2*t+2) <;> simp_all
  · rw [← (packed H rfl).1 i I]
    have A : Width (size d h) (f i)+Width (size d h) (group d 0 f i) = Width (size d h) whole := by
      change sum _ _ + sum _ _ = sum _ _
      rw [← sum_add]
      apply equal
      intro j J
      have t := partition H I J
      cases a : f i j <;> cases b : group d 0 f i j <;> simp [a,b,whole,asN] at *
    exact A.trans (all_width _)
end Clues

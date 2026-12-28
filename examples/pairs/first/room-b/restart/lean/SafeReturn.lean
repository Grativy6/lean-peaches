import KeepGoing

namespace SafeReturn

def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def negP (a : Prop) := ¬a
def allAt (X : Type) (p : X → Prop) := ∀ x, p x
def same (R : Type) (a b : R) := a = b
def allSteps (p : ∀ X A R : Type, (X → A → X) → (X → R) → Prop) :=
  ∀ X A R step read, p X A R step read
def allRestores (X R : Type) (p : (R → X) → Prop) := ∀ restore, p restore
abbrev Actions := List
abbrev Plan (A : Type) := List (Bool × A)
def run (X A : Type) (step : X → A → X) (x : X) (xs : List A) := xs.foldl step x
def plain (A : Type) (s : Plan A) := s.map Prod.snd
def reload (X A R : Type) := @KeepGoing.resume X A R

def Stable : ∀ X A R : Type, (X → A → X) → (X → R) → Prop :=
fun X A R step read => allAt X (fun x => allAt X (fun y =>
  implies (same R (read x) (read y)) (allAt A (fun a =>
    same R (read (step x a)) (read (step y a))))))

def Sound : ∀ X R : Type, (X → R) → (R → X) → Prop :=
fun X R read g => allAt X (fun x => same R (read (g (read x))) (read x))

def Single : ∀ X A R : Type, (X → A → X) → (X → R) → (R → X) → Prop :=
fun X A R step read g => allAt X (fun x => allAt A (fun a =>
  same R (read (step (g (read x)) a)) (read (step x a))))

def Safe : ∀ X A R : Type, (X → A → X) → (X → R) → (R → X) → Prop :=
fun X A R step read g => allAt X (fun x => allAt (Plan A) (fun s =>
  same R (read (reload X A R step read g x s)) (read (run X A step x (plain A s)))))

def FutureLaw : Prop :=
allSteps (fun X A R step read => iffP (Stable X A R step read)
  (allAt X (fun x => allAt X (fun y => implies (same R (read x) (read y))
   (allAt (Actions A) (fun xs => same R (read (run X A step x xs)) (read (run X A step y xs))))))))

def RestartLaw : Prop :=
allSteps (fun X A R step read => allRestores X R (fun g => implies (Sound X R read g)
  (iffP (Safe X A R step read g) (Stable X A R step read))))

def SingleLaw : Prop :=
allSteps (fun X A R step read => allRestores X R (fun g =>
  iffP (Safe X A R step read g) (Single X A R step read g)))

theorem future_law : FutureLaw := by
  intro X A R step read
  exact KeepGoing.stable_iff step read

theorem restart_law : RestartLaw := by
  intro X A R step read g h
  exact KeepGoing.safe_restart_iff step read g h

theorem single_law : SingleLaw := by
  intro X A R step read g
  constructor
  · intro h x a
    exact h x [(true,a)]
  · intro h
    have stable : Stable X A R step read := by
      intro x y e a
      have u := h x a
      have v := h y a
      unfold same at e u v
      rw [e] at u
      exact u.symm.trans v
    intro x s
    change read (KeepGoing.resume step read g x s) = read ((s.map Prod.snd).foldl step x)
    induction s generalizing x with
    | nil => rfl
    | cons c s ih =>
      obtain ⟨flag,a⟩ := c
      rw [KeepGoing.resume, ih, List.map_cons,List.foldl_cons]
      apply (future_law X A R step read).mp stable
      cases flag
      · rfl
      · exact h x a

end SafeReturn

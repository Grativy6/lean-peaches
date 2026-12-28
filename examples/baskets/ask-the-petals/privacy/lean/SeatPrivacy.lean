import FourReplies

namespace SeatPrivacy
open Candidates Inspect SmallMessages LocalTalk FourReplies
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


open LocalTalk.Plan

-- The listener hears the ordered bits, including the point of termination.
def transcript (xs : List Nat) : Plan → List Bool
  | guess _ => []
  | ask j f y n => let b := f (atSeat j xs)
                   b :: (if b then transcript xs y else transcript xs n)

def Quiet (p : Plan) (t : Code) :=
  ∀ xs ys, xs.Perm (rows t) → ys.Perm (rows t) → transcript xs p = transcript ys p

theorem restrict_law (j : Seat) (f : Nat → Bool) (y n : Plan) (t : Code)
    (i : t∈quartets) (x : Nat) (m : x∈rows t) (h : Quiet (ask j f y n) t) :
    Quiet (if f x then y else n) t ∧
    run (rows t) (ask j f y n) = run (rows t) (if f x then y else n) := by
  obtain ⟨zs,p,z⟩ := place_law _ (lengths_law t i) _ m j
  have fixed (xs : List Nat) (a : xs.Perm (rows t)) : f (atSeat j xs)=f x := by
    have e := h xs zs a p
    simp only [transcript,List.cons.injEq,z] at e
    exact e.1
  constructor
  · intro xs ys a b
    have e := h xs ys a b
    simp only [transcript,List.cons.injEq,fixed xs a,fixed ys b] at e
    cases v : f x <;> simp [v] at e ⊢ <;> exact e
  · have v := fixed _ (List.Perm.refl _)
    cases e : f x <;> simp [run,v,e]

theorem common_law (p : Plan) (t s : Code) (i : t∈quartets) (k : s∈quartets)
    (x : Nat) (m : x∈rows t) (b : x∈rows s) (a : Quiet p t) (c : Quiet p s) :
    run (rows t) p = run (rows s) p := by
  induction p with
  | guess r => rfl
  | ask j f y n ih ig =>
    obtain ⟨h,e⟩ := restrict_law j f y n t i x m a
    obtain ⟨l,d⟩ := restrict_law j f y n s k x b c
    rw [e,d]
    cases z : f x <;> simp [z] at h l ⊢
    · exact ig h l
    · exact ih h l

theorem at_most_one_law (u : Nat) (p : Plan) (ok : LocalExact u p)
    (t s : Code) (i : t∈choices u none) (k : s∈choices u none)
    (a : Quiet p t) (b : Quiet p s) : t=s := by
  obtain ⟨x,m,z⟩ := LocalTalk.pair_law _ _ _ i k
  have h := common_law p t s ((choices_law _ _ _).mp i).1 ((choices_law _ _ _).mp k).1 x m z a b
  rwa [ok t i _ (List.Perm.refl _),ok s k _ (List.Perm.refl _)] at h

def firstCheck (t : Code) :=
  let ts := choices t.1 none
  let top := ts.headD (0,0)
  if ts.length==5 then (rows top).all (fun x => test ts [3,5,9,17,6] x && test ts [3,5,9,17] x) else true

theorem first_table_law : quartets.all firstCheck=true := by decide +kernel

theorem sharp_law (u : Nat) (h : multiplicity u=5) :
    ∃ t, t∈choices u none ∧ Quiet (interview u) t := by
  have n := (bare_law u).trans h
  let t := (choices u none).headD (0,0)
  have mem : t∈choices u none := by
    unfold t
    generalize choices u none = l at n ⊢
    cases l with
    | nil => simp at n
    | cons a b => exact List.mem_cons_self
  obtain ⟨i,p,_⟩ := (choices_law _ _ _).mp mem
  have v := List.all_eq_true.mp first_table_law t i
  unfold firstCheck at v
  rw [p] at v
  simp only [n,beq_self_eq_true,↓reduceIte] at v
  have good (x : Nat) (ix : x∈rows t) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp v x ix)
  have perm (xs : List Nat) (g : xs.Perm (rows t)) :
      transcript xs (interview u) = [true,true,true] := by
    have len := g.length_eq.trans (lengths_law _ i)
    rcases xs with _|⟨a,_|⟨b,_|⟨c,r⟩⟩⟩
    · simp at len
    · simp at len
    · simp at len
    have ha := (good a (g.mem_iff.mp (by simp))).1
    have hb := (good b (g.mem_iff.mp (by simp))).1
    have hc := (good c (g.mem_iff.mp (by simp))).2
    simp [interview,n,tree,atSeat,transcript,ha,hb,hc,select]
  exact ⟨t,mem,fun xs ys a b => (perm xs a).trans (perm ys b).symm⟩
end SeatPrivacy

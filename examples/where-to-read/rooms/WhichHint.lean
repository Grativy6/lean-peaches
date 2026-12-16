import Hint

namespace PrimeWorkshop.Loop
open PrimeWorkshop.Handle
open CleanPeaches.CorpusReceipt

variable {r : ℕ} {f : Bool → ℕ → ZMod 2}

/-- Allow the receiver to keep the entire test number, not only its bit. -/
def Full (r : ℕ) (f : Bool → ℕ → ZMod 2) :=
  WithTest 22 (fun w => f (clue r w.g) (prior w))

theorem upgrade (ok : Hint r f) : Full r f := by
  apply (decodes_iff ..).mpr
  intro x y same obs
  have g : x.val.g = y.val.g := congrArg Prod.fst obs
  have last : current x.val = current y.val := congrArg Prod.snd obs
  exact (decodes_iff ..).mp ok x y same (Prod.ext (congrArg (clue r) g) last)

/-- The obstruction needs only cases with g equal to the final reading. -/
def AtProduct (r : ℕ) (f : Bool → ℕ → ZMod 2) :=
  ∀ x y : AtGap 22, x.val.g = current x.val → y.val.g = current y.val →
    current x.val = current y.val →
    f (clue r x.val.g) (prior x.val) = f (clue r y.val.g) (prior y.val) →
    x.val.p = y.val.p

theorem product_bound (ok : Full r f) : AtProduct r f := by
  intro x y a b last eq
  have g := a.trans (last.trans b.symm)
  exact (decodes_iff ..).mp ok x y eq (Prod.ext g last)

theorem other_pair (pr : r.Prime) (ok : AtProduct r f) {p q : ℕ} (pp : p.Prime) (pq : q.Prime)
    (high : 23 < p) (edge : meets 22 p q) (a : r ≠ p) (b : r ≠ q) :
    f false p ≠ f false q := by
  obtain ⟨lt,lo,hi⟩ := edge
  have h := both_edges pp pq (d:=22) high lt lo hi
  obtain ⟨x,l,g,u,X⟩ := product_case pp pq high lt.ne h.1
  obtain ⟨y,t,k,v,Y⟩ := product_case pq pp (high.trans lt) lt.ne' h.2
  rw [mul_comm q] at k v
  have no : ¬r ∣ p*q := by
    rw [pr.dvd_mul,Nat.prime_dvd_prime_iff_eq pr pp,Nat.prime_dvd_prime_iff_eq pr pq]
    exact not_or.mpr ⟨a,b⟩
  intro eq
  have same : f (clue r x.val.g) (prior x.val) = f (clue r y.val.g) (prior y.val) := by
    rw [g,k,X,Y,clue,decide_eq_false no,eq]
  have e : x.val.p=y.val.p :=
    ok x y (g.trans u.symm) (k.trans v.symm) (u.trans v.symm) same
  exact lt.ne (l.symm.trans (e.trans t))

theorem forced (pr : r.Prime) (ok : AtProduct r f) : r ∈ keys := by
  by_contra off
  simp [keys] at off
  obtain ⟨a,b,c,t⟩ := off
  have e := other_pair pr ok (by decide : Nat.Prime 29) (by decide : Nat.Prime 37)
    (by decide) (by decide) a c
  have h := other_pair pr ok (by decide : Nat.Prime 37) (by decide : Nat.Prime 53)
    (by decide) (by decide) c t
  have j := other_pair pr ok (by decide : Nat.Prime 31) (by decide : Nat.Prime 53)
    (by decide) (by decide) b t
  have same : ∀ i j k : ZMod 2, i ≠ j → k ≠ j → i=k := by decide +kernel
  have odd : f false 29 ≠ f false 31 := by
    intro eq
    exact j (eq.symm.trans (same _ _ _ e h.symm))
  have finish (z : ℕ) (hz : z.Prime) (l : meets 22 29 z) (u : meets 22 31 z)
      (o : r ≠ z) : False :=
    odd (same _ _ _ (other_pair pr ok (by decide) hz (by decide) l a o)
      (other_pair pr ok (by decide) hz (by decide) u b o))
  by_cases w : r = 41
  · exact finish 43 (by decide) (by decide) (by decide) (by omega)
  · exact finish 41 (by decide) (by decide) (by decide) w

theorem prime_hints (pr : r.Prime) :
    ((∃ f, Hint r f) ↔ r ∈ keys) ∧ ((∃ f, Full r f) ↔ r ∈ keys) := by
  constructor
  · exact ⟨fun ⟨_,h⟩ => forced pr (product_bound (upgrade h)),fun m => ⟨_,works m⟩⟩
  · exact ⟨fun ⟨_,h⟩ => forced pr (product_bound h),fun m => ⟨_,upgrade (works m)⟩⟩

#print axioms prime_hints
end PrimeWorkshop.Loop

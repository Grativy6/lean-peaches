import SumTag

/-! Only two factors are needed to force each inequality. The
two sides even use the very same test number. -/
namespace PrimeWorkshop.Loop
open PrimeWorkshop.Handle
open CleanPeaches.CorpusReceipt

variable {d p q : ℕ} {T : Type} {f : ℕ → T}

/-- Give the receiver the test number as well. -/
def WithTest (d : ℕ) (send : Case → T) :=
  Decodes (fun a : AtGap d => send a.val) (fun a => a.val.p)
    (fun a => (a.val.g,current a.val))

theorem product_case (hp : Nat.Prime p) (hq : Nat.Prime q) (bound : d+1 < p)
    (ne : p ≠ q) (hit : q ∣ (p+d).choose (d+1)) :
    ∃ w : AtGap d, w.val.p = p ∧ w.val.g = p*q ∧
      current w.val = p*q ∧ prior w.val = q := by
  let w : Case := ⟨p+d,p,p*q,direct hp bound,dvd_mul_right ..⟩
  have leg : gap w = d := by simp [gap,w]
  have mul : p*q ∣ (p+d).choose (d+1) := by
    have arrived : p ∣ (p+d).choose (d+1) := by
      simpa using (edge (direct hp bound)).2
    exact (hp.coprime_iff_not_dvd.mpr
      (fun bad => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp bad))).mul_dvd_of_dvd_of_dvd
        arrived hit
  have same : current w = p*q := by
    rw [current,ask,leg]
    exact Nat.gcd_eq_left mul
  refine ⟨⟨w,leg⟩,rfl,rfl,same,?_⟩
  change prior w = q
  have divides_test : prior w ∣ p*q := Nat.gcd_dvd_left ..
  have relation := reconstruction (prior w) (current w)
  rw [answer,same,Nat.gcd_eq_left divides_test] at relation
  exact Nat.eq_of_mul_eq_mul_left hp.pos relation

theorem paired (hp : Nat.Prime p) (hq : Nat.Prime q) (bound : d+1 < p)
    (lt : p < q) (lo : q ≤ p+d) (hi : 2*p ≤ q+d) :
    ∃ x y : AtGap d, x.val.p = p ∧ y.val.p = q ∧ x.val.g = y.val.g ∧
      current x.val = current y.val ∧ prior x.val = q ∧ prior y.val = p := by
  have h := both_edges hp hq bound lt lo hi
  obtain ⟨x,a,b,c,e⟩ := product_case hp hq bound lt.ne h.1
  obtain ⟨y,i,j,k,r⟩ := product_case hq hp (bound.trans lt) lt.ne' h.2
  rw [mul_comm q] at j k
  exact ⟨x,y,a,i,b.trans j.symm,c.trans k.symm,e,r⟩

theorem before_needed (ok : WithTest d (fun w => f (prior w))) : Label d f := by
  intro a b pa pb h lt u v eq
  obtain ⟨x,y,r,s,t,g,c,e⟩ := paired pa pb h lt u v
  have htag : f (prior x.val) = f (prior y.val) := by rw [c,e,eq]
  have hsame : x.val.p = y.val.p := (decodes_iff ..).mp ok x y htag (Prod.ext t g)
  exact lt.ne (r.symm.trans (hsame.trans s))

theorem target_needed (ok : WithTest d (fun w => f w.p)) : Label d f := by
  intro a b pa pb h lt u v eq
  obtain ⟨x,y,r,s,t,g,_,_⟩ := paired pa pb h lt u v
  have htag : f x.val.p = f y.val.p := by rw [r,s,eq]
  have hsame : x.val.p = y.val.p := (decodes_iff ..).mp ok x y htag (Prod.ext t g)
  exact lt.ne (r.symm.trans (hsame.trans s))

theorem before_extra (ok : Before d f) : WithTest d (fun w => f (prior w)) :=
  (decodes_iff ..).mpr (fun x y same eq =>
    (decodes_iff ..).mp ok x y same (congrArg Prod.snd eq))

theorem target_extra (ok : Target d f) : WithTest d (fun w => f w.p) :=
  (decodes_iff ..).mpr (fun x y same eq =>
    (decodes_iff ..).mp ok x y same (congrArg Prod.snd eq))

/-- The equality is about existence for the given alphabet. The code
on an entire earlier gcd generally differs from the code on one prime. -/
theorem equal_price (d : ℕ) (G : Type) [AddCommGroup G] :
    ((∃ f : ℕ → G, Before d f) ↔ ∃ f : ℕ → G, Label d f) ∧
    ((∃ f : ℕ → G, Target d f) ↔ ∃ f : ℕ → G, Label d f) := by
  constructor
  · exact ⟨fun ⟨f,h⟩ => ⟨f,before_needed (before_extra h)⟩,
      fun ⟨_,h⟩ => ⟨_,earlier_enough h⟩⟩
  · exact ⟨fun ⟨f,h⟩ => ⟨f,target_needed (target_extra h)⟩,
      fun ⟨_,h⟩ => ⟨_,target_enough h⟩⟩

#print axioms paired
#print axioms before_needed
#print axioms equal_price
end PrimeWorkshop.Loop

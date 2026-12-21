import Road

/- Fix the change count. At this slice of the public clock report,
   the receiver's available outputs form a single set of offsets. -/
namespace Slice
open RingJob Selection Origin Finset
open scoped Fin.NatCast

variable {h : ℕ} [NeZero h] {f m : ℕ}

def lit (w : Word h) : Finset (Fin h) := univ.filter (fun i => w i=true)

omit [NeZero h] in
theorem member {w : Word h} {i} : i∈lit w ↔ w i=true := by simp [lit]

def mask (A : Finset (Fin h)) : Word h := fun i => decide (i∈A)

omit [NeZero h] in
theorem recorded (A : Finset (Fin h)) : lit (mask A)=A := by
  ext i
  simp [member,mask]

theorem moved_set (w : Word h) (s : Fin h) :
    lit (move w s) = (lit w).image (· - s) := by
  ext i
  rw [member,move,mem_image]
  constructor
  · intro hit
    exact ⟨s+i,member.mpr hit,by simp⟩
  rintro ⟨j,m,e⟩
  subst i
  simpa using member.mp m

theorem invariant (w : Word h) (s : Fin h) : changes (move w s)=changes w := by
  change (lit _).card=(lit _).card
  rw [moved_set,card_image_of_injective]
  exact sub_left_injective

theorem mixed_of {w : Word h} (start : w 0=true) (l : changes w<h) : marked w := by
  refine ⟨start,?_⟩
  by_contra! bad
  have e : lit w=univ := by
    apply eq_univ_of_forall
    intro i
    exact member.mpr (by simpa using bad i)
  change (lit w).card < h at l
  rw [e,card_univ,Fintype.card_fin] at l
  omega

def domain (f : ℕ) (w : Word h) := marked w ∧ changes w=f

def rule (f : ℕ) (F : Word h → Fin h) :=
  (∀ w, domain f w → edge w (F w)) ∧
  (∀ w, domain f w → ∀ s, w s=true → s+F (move w s)=F w)

/-- The change count f is public. A fixed f lets the receiver
    specialize its decoder. -/
def fits (h f m : ℕ) [NeZero h] :=
  ∃ send : Word h → Fin m, ∃ read : Fin m → Fin h, rule f (fun w => read (send w))

theorem moved_domain {w : Word h} (p : domain f w) {s} (l : w s=true) :
    domain f (move w s) := ⟨moved p.1 l,(invariant _ _).trans p.2⟩

theorem possible {A : Finset (Fin h)} (p : A.card=f) (l : f<h) {i} (m : i∈A) :
    domain f (move (mask A) i) := by
  have e : changes (move (mask A) i) = f := by
    rw [invariant]
    change (lit _).card=f
    rw [recorded,p]
  exact ⟨mixed_of (by simp [move,mask,m]) (by omega),e⟩

/-- Every start on the same ring must receive the same physical
    answer b, so all distances from the active starts to b occur. -/
theorem answer {F : Word h → Fin h} (r : rule f F)
    {S : Finset (Fin h)} (cost : ∀ w, domain f w → F w ∈ S)
    {A : Finset (Fin h)} (p : A.card=f) (pos : 0<f) (small : f<h) :
    ∃ b ∈ A, ∀ a ∈ A, b-a ∈ S := by
  obtain ⟨i,m⟩ := card_pos.mp (show 0<A.card by omega)
  have ok := possible p small m
  let b := i + F (move (mask A) i)
  have nb : b∈A := by
    have g := (r.1 _ ok).1
    simpa [move,mask,b] using g
  refine ⟨b,nb,?_⟩
  intro a n
  have x : move (mask A) i (a-i)=true := by simp [move,mask,n]
  have v := r.2 _ ok _ x
  rw [composition,add_sub_cancel] at v
  have e : b-a=F (move (mask A) a) := by
    unfold b
    rw [← v,← add_assoc,add_sub_cancel,add_sub_cancel_left]
  rw [e]
  exact cost _ (possible p small n)

def unused (S : Finset (Fin h)) := (Sᶜ).image Neg.neg

omit [NeZero h] in
theorem unused_iff {S : Finset (Fin h)} {i} :
    i∈unused S ↔ -i∉S := by
  simp [unused,mem_image,neg_eq_iff_eq_neg]

theorem available (p : fits h f m) :
    ∃ S : Finset (Fin h), S.card≤m ∧ (-1 : Fin h)∉S ∧
      ∃ F, rule f F ∧ ∀ w, domain f w → F w∈S := by
  obtain ⟨s,v,g⟩ := p
  let V := univ.image v
  have u : V.card≤m := card_image_le.trans (by simp)
  refine ⟨V.erase (-1),(card_le_card (erase_subset _ _)).trans u,notMem_erase _ _,_,g,?_⟩
  intro w t
  apply mem_erase.mpr
  refine ⟨?_,mem_image.mpr ⟨s w,mem_univ _,rfl⟩⟩
  intro bad
  have e := (g.1 w t).2
  dsimp only at bad e
  rw [bad,neg_add_cancel,t.1.1] at e
  contradiction

theorem forbidden {F : Word h → Fin h} (r : rule f F)
    {S : Finset (Fin h)} (cost : ∀ w, domain f w → F w∈S)
    (pos : 0<f) (small : f<h) : Road.escape (unused S) f := by
  intro A p e
  obtain ⟨b,m,g⟩ := answer r cost p pos small
  obtain ⟨a,n,u⟩ := e b m
  rw [unused_iff,neg_sub] at u
  exact u (g a n)

theorem lower (p : fits h f m) (pos : 0<f) (small : f<h) :
    h-(h-1)/f ≤ m := by
  obtain ⟨S,l,x,F,r,q⟩ := available p
  have one : (1 : Fin h) ∈ unused S := unused_iff.mpr x
  have z : (0 : Fin h) ∉ unused S := by
    intro bad
    rw [unused_iff,neg_zero] at bad
    have b : f ≤ (univ : Finset (Fin h)).card := by simpa using small.le
    obtain ⟨A,_,v⟩ := exists_subset_card_eq b
    obtain ⟨a,t,u⟩ := answer r q v pos small
    exact bad (by simpa using u a t)
  have k := Road.limit one z small.le (forbidden r q pos small)
  rw [unused,card_image_of_injective _ neg_injective,card_compl,Fintype.card_fin] at k
  have u : h-S.card ≤ (h-1)/f := by
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
    omega
  omega

end Slice

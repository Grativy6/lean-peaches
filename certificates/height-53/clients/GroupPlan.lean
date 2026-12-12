import clients.PeriodGroups

/-! Combine a covering list of groups, allowing their individual
centers to move as long as the sum of the shifts stays exact. -/
namespace CleanPeaches.PeriodGroups
open ListRow Finset

abbrev Plan := List Group

def pos (g : Plan) := g.flatMap Group.plus
def neg (g : Plan) := g.flatMap Group.minus
def offsetP (g : Plan) := (g.map Group.add).sum
def offsetN (g : Plan) := (g.map Group.sub).sum
def limit (g : Plan) := (g.map Group.cap).sum

def ok (R : ℕ) : Plan → Prop
  | [] => True
  | g::gs => g.valid R ∧ ok R gs

instance (R : ℕ) (l : Plan) : Decidable (ok R l) := by
  induction l with
  | nil => exact isTrue trivial
  | cons g gs ih => rw [ok];infer_instance

def order (x y : ℕ × ℕ) := x.1 ≤ y.1
instance : DecidableRel order := fun x y ↦ inferInstanceAs (Decidable (x.1 ≤ y.1))
def Fits (R : ℕ) (l : Plan) (p n : Terms) (b : ℕ) : Prop :=
  ok R l ∧ offsetN l = b + offsetP l ∧
    (pos l).insertionSort order = p.insertionSort order ∧ (neg l).insertionSort order = n.insertionSort order

instance (R : ℕ) (l : Plan) (p n : Terms) (b : ℕ) : Decidable (Fits R l p n b) := by
  unfold Fits
  infer_instance

theorem formula (l : Terms) (k : ℕ) :
    amount l k = (l.map (fun z ↦ z.2 * HeightTen.tooth z.1 k)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨a,b⟩ := x; simp [amount,ih]

theorem permuted {a b : Terms} (e : a.insertionSort order = b.insertionSort order) (k : ℕ) :
    amount a k = amount b k := by
  have h := (List.perm_insertionSort order a).symm.trans
    (e.symm ▸ List.perm_insertionSort order b : (a.insertionSort order).Perm b)
  rw [formula,formula]
  exact (h.map _).sum_eq

def bill (l : Plan) (k : ℕ) :=
  FiniteRadius.gap (amount (pos l) k + offsetP l) (amount (neg l) k + offsetN l)

theorem append (a b : Terms) (k : ℕ) : amount (a++b) k = amount a k + amount b k := by
  simp only [formula,List.map_append,List.sum_append]

theorem one_more (g : Group) (l : Plan) (k : ℕ) :
    bill (g::l) k ≤ g.mag k + bill l k := by
  simp only [bill,offsetP,offsetN,pos,neg,List.flatMap_cons,append,List.map_cons,
    List.sum_cons,Group.mag,Group.left,Group.right,FiniteRadius.gap]
  omega

theorem plan_bound {R : ℕ} {l : Plan} (h : ok R l) (s m : ℕ) :
    (∑ i ∈ range m, bill l (s+i)) ≤ (m+R)*limit l := by
  induction l with
  | nil => simp [bill,pos,neg,offsetP,offsetN,amount,FiniteRadius.gap,limit]
  | cons g gs ih =>
    rw [ok] at h
    apply (sum_le_sum (fun i _ ↦ one_more g gs (s+i))).trans
    rw [sum_add_distrib]
    apply (Nat.add_le_add (Group.total h.1 s m) (ih h.2)).trans_eq
    simp [limit,Nat.mul_add]

def running (p n : Terms) (b D : ℕ) :=
  AbelCounter.primitive (amount p) (fun k ↦ b + amount n k) D

theorem enclose {R b : ℕ} {l : Plan} {p n : Terms} (h : Fits R l p n b) (s m D : ℕ) :
    (∑ i ∈ range m, |(running p n b D (s+i):ℝ)|) ≤
      ((m:ℝ)+R) * ((limit l:ℝ)/D) := by
  have eq (i : ℕ) (_ : i ∈ range m) :
      |(running p n b D (s+i):ℝ)| = (bill l (s+i):ℝ)/D := by
    rw [running,AbelCounter.primitive_abs,bill,permuted h.2.2.1,permuted h.2.2.2,h.2.1]
    congr 2
    unfold FiniteRadius.gap
    omega
  rw [sum_congr rfl eq,←Finset.sum_div,←Nat.cast_sum,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast plan_bound h.1 s m

end CleanPeaches.PeriodGroups

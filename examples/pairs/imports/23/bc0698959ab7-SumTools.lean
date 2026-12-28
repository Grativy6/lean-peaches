import ChangedNames

namespace Slips

def tick (b : Bool) := if b then 1 else 0
def weight (n : Nat) (h : Plan) := sum n (fun i => tick (h i))

theorem raise {f g : Word} {n : Nat} (H : ∀ i,i<n → f i≤g i) : sum n f≤sum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i I => H _ (by omega))) (H n (by omega))

theorem equal {f g : Word} {n : Nat} (H : ∀ i,i<n → f i=g i) : sum n f=sum n g := by
  exact Nat.le_antisymm (raise (fun i I => Nat.le_of_eq (H i I)))
    (raise (fun i I => Nat.le_of_eq (H i I).symm))

theorem add (n : Nat) (f g : Word) :
    sum n (fun i => f i+g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih];omega

theorem constant (n t : Nat) : sum n (fun _ => t)=n*t := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,Nat.succ_mul]

theorem scale (n : Nat) (f : Word) (d : Nat) :
    sum n (fun i => d*f i) = d*sum n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum,ih,Nat.mul_add]

theorem change_order (n m : Nat) (f : Nat → Word) :
    sum n (fun i => sum m (f i)) = sum m (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => simp [sum,constant]
  | succ n ih => simp only [sum,ih,add]

theorem selection (n : Nat) (f : Word) {k} (H : k<n) :
    sum n (fun i => if k=i then f i else 0) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum]
    by_cases e : k=n
    · subst k
      have G : sum n (fun i => if n=i then f i else 0) = sum n (fun _ => 0) :=
        equal (fun i I => ite_eq_right (by omega))
      simp [G,constant]
    rw [ih (by omega),ite_eq_right e,Nat.add_zero]

theorem one_here {h : Plan} {x n} (X : x<n) (L : h x=true) : 1≤weight n h := by
  have U := selection n (fun _ => 1) X
  refine Nat.le_trans (Nat.le_of_eq U.symm) (raise ?_)
  intro i _
  split
  · rename_i E;subst i;rw [L];exact Nat.le_refl _
  exact Nat.zero_le _

theorem hit (n : Nat) (h : Plan) :
    weight n h = ((List.range n).filter h).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold weight at *
    rw [sum,ih,List.range_succ,List.filter_append,List.length_append]
    cases H : h n <;> simp [tick,H]

theorem window_price {n r : Nat} (h : Plan) (f : Word)
    (B : ∀ i,i<n → h i=true → f i<r)
    (D : ∀ i j,i<n → j<n → h i=true → h j=true → f i=f j → i=j) :
    weight n h≤r := by
  let xs := (List.range n).filter h
  have P (i) : i∈xs → i<n ∧ h i=true := by simp [xs]
  have U : (xs.map f).Nodup := by
    have N : xs.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ N
    intro i j I J ne E
    exact ne (D _ _ (P i I).1 (P j J).1 (P i I).2 (P j J).2 E)
  have S : xs.map f ⊆ List.range r := by
    intro y Y
    obtain ⟨i,I,rfl⟩ := List.mem_map.mp Y
    exact List.mem_range.mpr (B i (P i I).1 (P i I).2)
  rw [hit]
  simpa only [List.length_map,List.length_range] using U.length_le_of_subset S

theorem capacity {n s r : Nat} {f g : Word} (h : Plan)
    (F : small n s f) (G : small n r g) (E : complete n f g) :
    sum n (fun x => tick (h (f x))) ≤ r * weight s h := by
  have J := (complete_iff _ _ _).mp E
  have L : sum n (fun x => tick (h (f x))) =
      sum n (fun x => sum s (fun y => if f x=y then tick (h y) else 0)) :=
    equal (fun x X => (selection s (fun y => tick (h y)) (F x X)).symm)
  rw [L,change_order n s (fun x y => if f x=y then tick (h y) else 0)]
  unfold weight
  rw [←scale]
  apply raise
  intro y _
  cases h y with
  | false =>
    simp [tick,constant]
  | true =>
    have U := window_price (n:=n) (r:=r) (fun x => decide (f x=y)) g
      (fun _ X _ => G _ X)
      (fun i j I K B C D => J _ _ I K ((of_decide_eq_true B).trans (of_decide_eq_true C).symm) D)
    simpa [weight,tick] using U

theorem splice (n m : Nat) (f : Word) :
    sum (n+m) f = sum n f + sum m (fun x => f (n+x)) := by
  induction m with
  | zero => simp [sum]
  | succ m ih => rw [Nat.add_succ,sum,ih, Nat.add_assoc];rfl

theorem blocks (p q : Nat) (f : Word) :
    sum (p*q) f = sum p (fun i => sum q (fun t => f (i*q+t))) := by
  induction p with
  | zero => simp [sum]
  | succ p ih => rw [Nat.succ_mul,splice,ih];rfl

def moved (q : Nat) (f : Word) (x : Nat) := !(f x==x/q)

theorem change_count (p q : Nat) (f : Word) (Q : 0<q) :
    weight (p*q) (moved q f)=cost p q f := by
  unfold weight cost
  rw [blocks]
  apply equal
  intro i _
  unfold fee keep
  rw [←hit]
  have H : sum q (fun t => tick (moved q f (i*q+t))) +
      weight q (fun t => f (i*q+t)==i)=q := by
    unfold weight
    rw [←add]
    refine Eq.trans (b:=sum q (fun _ => 1)) (equal ?_) (by rw [constant,Nat.mul_one])
    intro t T
    have R : (i*q+t)/q=i := by
      rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_div_left _ _ Q,Nat.div_eq_of_lt T,Nat.zero_add]
    unfold moved
    rw [R]
    dsimp only
    cases f (i*q+t)==i <;> rfl
  omega

end Slips

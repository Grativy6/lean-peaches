import ThreeRows

/-! Green at 0 and D, all Quiet positions between them.
Offsets are measured from the cheaper Green. -/
namespace PrimeWorkshop.Green.Line
open CleanPeaches.FirstDifferent

structure Layout where
  span : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  extra : List ℕ
  order : a ≤ b
  next : b ≤ c
  different : a < c
  space : c + b ≤ span
  inside : ∀ x ∈ extra, c ≤ x ∧ x+b ≤ span

variable (L : Layout)

def right := L.span - L.b

def desk : Desk ℕ where
  base := L.a
  leader := L.a
  rest := right L :: L.c :: L.extra
  l x := x - L.a
  r x := L.span - x - L.a
  cheap := by simp

theorem support (x : ℕ) (hx : x ∈ (desk L).rows) :
    x = L.a ∨ L.c ≤ x ∧ x + L.b ≤ L.span := by
  have s := L.space
  simp only [Desk.rows,desk,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|mem
  · exact Or.inl rfl
  · right; unfold right; omega
  · exact Or.inr ⟨le_rfl,s⟩
  · exact Or.inr (L.inside x mem)

theorem distances (x : ℕ) (hx : x ∈ (desk L).rows) :
    L.a + (desk L).l x = x ∧ L.a + (desk L).r x = L.span - x := by
  have s := support L x hx
  have := L.space
  have := L.order
  have := L.next
  simp only [desk]
  omega

theorem direct_start :
    (desk L).start (right L) = L.b - L.a ∧
    (desk L).leftCost (right L) = L.span - 2*L.a ∧
    (desk L).leftCost L.c = min (2*L.c) L.span - 2*L.a := by
  have := L.order
  have := L.space
  have := L.next
  simp only [Desk.leftCost,Desk.start,desk,right]
  omega

def chosen : Desk.Choice (desk L) id where
  v := right L
  w := L.c
  vin := by simp [desk,Desk.rows]
  win := by simp [desk,Desk.rows]
  vdiff := by
    have := L.space
    have := L.different
    change L.span - L.b ≠ L.a
    omega
  wdiff := L.different.ne'
  atStart := by
    intro q m dif
    have h := support L q m
    have := L.next
    have := L.order
    change q ≠ L.a at dif
    rw [(direct_start L).1]
    simp only [Desk.start,desk]
    omega
  onReturn := by
    intro q m dif
    have h := support L q m
    have := L.next
    have := L.order
    change q ≠ L.a at dif
    rw [(direct_start L).2.2]
    simp only [Desk.leftCost,Desk.start,desk]
    omega

theorem parameters :
    (desk L).rate = L.b - L.a ∧ (desk L).bridge = L.span - 2*L.a ∧
    (chosen L).direct = L.span - 2*L.b ∧
    (chosen L).margin = min (2*L.c) L.span - 2*L.b := by
  have := L.order
  have := L.next
  have := L.space
  have attainable : (desk L).rate ≤ (desk L).r (right L) :=
    (desk L).below _ (chosen L).vin
  obtain ⟨q,m,e⟩ := (desk L).attained (desk L).r
  obtain ⟨x,hx,eq⟩ := (desk L).attained (fun x => (desk L).r x + (desk L).l x)
  have sx := distances L x hx
  have sq := support L q m
  change (desk L).r q = (desk L).rate at e
  change (desk L).r x + (desk L).l x = (desk L).bridge at eq
  have px := support L x hx
  have pay := direct_start L
  unfold Desk.Choice.direct Desk.Choice.margin
  simp only [chosen]
  have fee : (desk L).r (right L) = L.b - L.a := by
    simp only [desk,right]
    omega
  have below : L.b - L.a ≤ (desk L).r q := by
    simp only [desk]
    omega
  omega

/-- With a more expensive rival, failure is possible precisely before
the midpoint. At the midpoint the saved row can arrive at the same time. -/
theorem criterion (n : ℕ) :
    Equivalent ((desk L).fare n) id (desk L).rows [L.a,right L] ↔
      L.a = L.b ∨ L.span ≤ 2*L.c ∨ n < 2*(L.c-L.a)/(L.b-L.a) := by
  change Equivalent _ _ _ [(desk L).leader,(chosen L).v] ↔ _
  rw [(chosen L).cutoff]
  obtain ⟨r,k,f,e⟩ := parameters L
  rw [r,k,f,e]
  have := L.order
  have := L.next
  have := L.space
  by_cases tie : L.a = L.b
  · simp [tie]
  by_cases wide : L.span ≤ 2*L.c
  · exact iff_of_true (Or.inl (by omega)) (Or.inr (Or.inl wide))
  have pos : 0 < L.b - L.a := by omega
  rw [min_eq_left (by omega : 2*L.c ≤ L.span)]
  have price : 2*(L.c-L.a) = (2*L.c-2*L.b)+2*(L.b-L.a) := by omega
  rw [price,Nat.add_mul_div_right _ _ pos]
  omega

theorem attainable (n : ℕ) :
    Equivalent ((desk L).fare n) id (desk L).rows [L.a,right L,L.c] :=
  (chosen L).save n

#print axioms parameters
#print axioms criterion
#print axioms attainable
end PrimeWorkshop.Green.Line

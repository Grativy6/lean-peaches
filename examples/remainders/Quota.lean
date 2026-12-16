import Four

/-! A lower bound on how many copies each of two suppliers provided.
The receiver knows this bound and has no further assignment information. -/
namespace PrimeWorkshop.Quota
open Four

variable {α : Type} [Fintype α] [DecidableEq α]
variable {r : ℕ} {u : Finset α} {t : Finset (Row α)}

def assign (u : Finset α) (x : α) := decide (x ∈ u)
def allowed (r : ℕ) (u : Finset α) := r ≤ u.card ∧ r ≤ uᶜ.card
def covers (r : ℕ) (t : Finset (Row α)) :=
  ∀ u : Finset α, allowed r u → works (assign u) t

def omitted (t : Finset (Row α)) : Finset α := Finset.univ.filter fun x => Sum.inr x ∉ t

theorem onto (pos : 0 < r) (ok : allowed r u) : Function.Surjective (assign u) := by
  rintro (_|_)
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (pos.trans_le ok.2)
    exact ⟨x,by simp [assign,Finset.mem_compl.mp hx]⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (pos.trans_le ok.1)
  exact ⟨x,by simp [assign,hx]⟩

theorem size_r (room : 2*r ≤ Fintype.card α) (size : u.card = r) : allowed r u :=
  ⟨size.ge,by rw [Finset.card_compl];omega⟩

omit [Fintype α] [DecidableEq α] in
private theorem take_size {s : Finset α} {n : ℕ} (small : n ≤ s.card) :
    ∃ q ⊆ s, q.card = n := by
  obtain ⟨q, hq⟩ := Finset.powersetCard_nonempty.mpr small
  exact ⟨q, Finset.mem_powersetCard.mp hq⟩

theorem zeros (room : 2*r ≤ Fintype.card α) (ok : covers r t) (b : Bool) :
    Sum.inl b ∈ t := by
  obtain ⟨q,_,size⟩ := take_size
    (s:=(Finset.univ : Finset α)) (n:=r) (by rw [Finset.card_univ];omega)
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp
    (representative (ok q (size_r room size)) (.inl b))
  cases i with
  | inl y => simpa [show y=b by simpa [name] using eq] using hi
  | inr y => simp [name] at eq

/-- The adversary can make any r omitted ones a whole supplier. -/
theorem threshold (pos : 0 < r) (room : 2*r ≤ Fintype.card α) :
    covers r t ↔ (∀ b, Sum.inl b ∈ t) ∧ (omitted t).card < r := by
  constructor
  · intro ok
    refine ⟨zeros room ok,?_⟩
    by_contra! le
    obtain ⟨q,sub,size⟩ := take_size le
    have yes := size_r room size
    have rep := (exact_cover (onto pos yes)).mp (ok q yes) (true,true)
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp rep
    cases i with
    | inl b => simp [name] at eq
    | inr x =>
      have hx : x ∈ q := by simpa [name,assign] using eq
      exact (Finset.mem_filter.mp (sub hx)).2 hi
  rintro ⟨both,low⟩ s hs
  have hit (a : Finset α) (size : r ≤ a.card) : ∃ x ∈ a, Sum.inr x ∈ t := by
    by_contra! miss
    have sub : a ⊆ omitted t :=
      fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,miss x hx⟩
    exact low.not_ge (size.trans (Finset.card_le_card sub))
  rw [exact_cover (onto pos hs)]
  rintro ⟨(_|_),b⟩
  · exact Finset.mem_image.mpr ⟨.inl b,both _,rfl⟩
  cases b
  · obtain ⟨x,hx,mem⟩ := hit sᶜ hs.2
    exact Finset.mem_image.mpr ⟨.inr x,mem,by simp [name,assign,Finset.mem_compl.mp hx]⟩
  obtain ⟨x,hx,mem⟩ := hit s hs.1
  exact Finset.mem_image.mpr ⟨.inr x,mem,by simp [name,assign,hx]⟩

theorem total (both : ∀ b, Sum.inl b ∈ t) :
    t.card + (omitted t).card = Fintype.card α + 2 := by
  have eq : tᶜ = (omitted t).image Sum.inr := by
    ext x
    cases x with
    | inl b => simp [both]
    | inr i => simp [omitted]
  have count := congrArg Finset.card eq
  rw [Finset.card_compl,Finset.card_image_of_injective _ Sum.inr_injective] at count
  have bound := Finset.card_le_univ t
  simp only [Row,Fintype.card_sum,Fintype.card_bool] at count bound
  omega

theorem exact_price (α : Type) [Fintype α] [DecidableEq α]
    (pos : 0 < r) (room : 2*r ≤ Fintype.card α) :
    (∃ t : Finset (Row α), covers r t ∧ t.card = Fintype.card α+3-r) ∧
    ∀ t : Finset (Row α), covers r t → Fintype.card α+3-r ≤ t.card := by
  constructor
  · obtain ⟨miss,_,size⟩ := take_size
      (s:=(Finset.univ : Finset α)) (n:=r-1) (by rw [Finset.card_univ];omega)
    let keep : Finset (Row α) := (miss.image Sum.inr)ᶜ
    have z (b : Bool) : Sum.inl b ∈ keep := by simp [keep]
    have eq : omitted keep = miss := by ext x; simp [keep,omitted]
    have h := total z
    rw [eq] at h
    exact ⟨keep,(threshold pos room).mpr ⟨z,by rw [eq];omega⟩,by omega⟩
  intro s ok
  obtain ⟨z,low⟩ := (threshold pos room).mp ok
  have h := total z
  omega

end PrimeWorkshop.Quota

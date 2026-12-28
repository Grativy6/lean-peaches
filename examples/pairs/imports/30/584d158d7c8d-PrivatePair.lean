import TagPrice
namespace Window.PrivatePair

-- The observer at i receives a binary message in convention a, meaning s XOR a.
abbrev Reader := ℕ → ℕ → Bool → Bool
def reads (d : Reader) (k i : ℕ) (a : Bool) :=
  ∀ s : Bool,d k i (s ^^ a) = s

def servesPair (d : Reader) (m i j : ℕ) :=
  ∀ a b : Bool,∃ k,k < m ∧ reads d k i a ∧ reads d k j b

def hidden (m : ℕ) :=
  ∃ d,∀ i j : ℕ,i < 4 → j < 4 → i ≠ j → servesPair d m i j

def shown (m : ℕ) :=
  ∀ i j : ℕ,i < 4 → j < 4 → i ≠ j → ∃ d,servesPair d m i j

def covers (t : ℕ → ℕ → Bool) (m i j : ℕ) :=
  ∀ a b : Bool,∃ k,k < m ∧ t k i = a ∧ t k j = b

def decode (t : ℕ → ℕ → Bool) : Reader := fun k i x => x ^^ t k i

theorem uncover {d m i j} (h : servesPair d m i j) :
    covers (fun k v => d k v false) m i j := by
  intro a b
  obtain ⟨k,hk,p,q⟩ := h a b
  exact ⟨k,hk,by simpa using p a,by simpa using q b⟩

theorem recover {t m i j} (h : covers t m i j) : servesPair (decode t) m i j := by
  intro a b
  obtain ⟨k,hk,p,q⟩ := h a b
  refine ⟨k,hk,?_,?_⟩
  · intro s
    simp [decode,p]
  · intro s
    simp [decode,q]

theorem four {t m i j} (h : covers t m i j) :
    4 ≤ m ∧ (m ≤ 4 → ∀ u v,u<m → v<m → t u i=t v i → t u j=t v j → u=v) := by
  let f := fun k : Fin m => (t k i,t k j)
  have onto : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨k,hk,p,q⟩ := h a b
    exact ⟨⟨k,hk⟩,Prod.ext p q⟩
  have lo : 4 ≤ m := by simpa using Fintype.card_le_of_surjective f onto
  refine ⟨lo,?_⟩
  intro hi u v hu hv p q
  have eq : m = 4 := le_antisymm hi lo
  have inj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,by simp [eq]⟩).1
  exact congrArg Fin.val (inj (a₁ := ⟨u,hu⟩) (a₂ := ⟨v,hv⟩) (Prod.ext p q))

theorem public_price (m : ℕ) : shown m ↔ 4 ≤ m := by
  constructor
  · intro h
    obtain ⟨d,u⟩ := h 0 1 (by decide) (by decide) (by decide)
    exact (four (uncover u)).1
  · intro h i j _ _ ne
    let t := fun k v : ℕ => if v = i then decide (2 ≤ k) else decide (k = 1 ∨ k = 3)
    refine ⟨decode t,recover ?_⟩
    intro a b
    have ji := Ne.symm ne
    cases a <;> cases b
    · exact ⟨0,by omega,by simp [t],by simp [t,ji]⟩
    · exact ⟨1,by omega,by simp [t],by simp [t,ji]⟩
    · exact ⟨2,by omega,by simp [t],by simp [t,ji]⟩
    · exact ⟨3,by omega,by simp [t],by simp [t,ji]⟩

-- Row zero lights every column. Rows 1 to 4 light one each.
def five (k x : ℕ) := decide (k = 0 ∨ k = x + 1)

theorem five_works {m i j : ℕ} (h : 5 ≤ m) (hi : i < 4) (hj : j < 4) (ne : i ≠ j) :
    covers five m i j := by
  intro a b
  cases a <;> cases b
  · have third : ∃ k : ℕ,k < 4 ∧ k ≠ i ∧ k ≠ j := by
      by_cases e : i=0 ∨ j=0
      · by_cases u : i=1 ∨ j=1
        · exact ⟨2,by omega⟩
        · exact ⟨1,by omega⟩
      · exact ⟨0,by omega⟩
    obtain ⟨k,hk,p,q⟩ := third
    exact ⟨k+1,by omega,by simp [five,p],by simp [five,q]⟩
  · exact ⟨j+1,by omega,by simp [five,Ne.symm ne],by simp [five]⟩
  · exact ⟨i+1,by omega,by simp [five],by simp [five,ne]⟩
  · exact ⟨0,by omega,by simp [five],by simp [five]⟩

-- In a four-row table each column repeats its first value in another row.
-- No two columns may use the same repeat row, yet only three rows remain.
theorem five_needed {m} (h : hidden m) : 5 ≤ m := by
  obtain ⟨d,u⟩ := h
  let t := fun k v => d k v false
  have pair (i j : ℕ) (hi : i<4) (hj : j<4) (ne : i≠j) : covers t m i j :=
    uncover (u i j hi hj ne)
  have lo := (four (pair 0 1 (by decide) (by decide) (by decide))).1
  by_contra no
  have hi : m ≤ 4 := by omega
  have repeatRow (i : Fin 4) : ∃ v : Fin 3,t (v.val+1) i=t 0 i := by
    obtain ⟨j,hj,ne⟩ : ∃ j : ℕ,j<4 ∧ i.val ≠ j := by
      by_cases e : i.val=0
      · exact ⟨1,by omega⟩
      · exact ⟨0,by omega⟩
    obtain ⟨k,hk,p,q⟩ := pair i j i.isLt hj ne (t 0 i) (!(t 0 j))
    have nz : k ≠ 0 := by
      intro eq
      subst k
      simp at q
    exact ⟨⟨k-1,by omega⟩,by simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using p⟩
  choose f good using repeatRow
  have inj : Function.Injective f := by
    intro i j e
    by_contra neq
    have both := (four (pair i j i.isLt j.isLt (fun q => neq (Fin.ext q)))).2 hi
    have p := good i
    rw [e] at p
    have := both _ _ (by show (f j).val+1 < m; omega) (by show 0<m; omega) p (good j)
    omega
  have := Fintype.card_le_of_injective f inj
  simp at this

theorem private_price (m : ℕ) : hidden m ↔ 5 ≤ m := by
  exact ⟨five_needed,fun h => ⟨decode five,fun _ _ a b c => recover (five_works h a b c)⟩⟩
end Window.PrivatePair

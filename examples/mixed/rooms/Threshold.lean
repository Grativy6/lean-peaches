import Recover
import Late
import Before

/-! Two questions. Can recording only the histogram add ambiguity where
the actual remnants suffice? Do the remnants themselves suffice everywhere?
All loss bounds count entries, and k+2 is known. -/
namespace LostDigits
open Finset Seven BinarySlices.Ticket CleanPeaches.CorpusReceipt

abbrev File (k d : ℕ) :=
  {w : Model × Finset ℕ // stretch d (row (2^k) w.1) w.2}

def reads (q k d : ℕ) := Decodes (fun w : File k d => view k w.val.1)
  (fun w => w.val.1) (fun w => hist q w.val.2)

def preserves (q D : ℕ) :=
  ∀ k d : ℕ, 1 ≤ k → d ≤ D → survives (2^k) d (view k) → reads q k d

def universal (q D : ℕ) := ∀ k : ℕ, 1 ≤ k → reads q k D

theorem reads_iff (q k d : ℕ) :
    reads q k d ↔ ∀ i j r s, view k i = view k j →
      stretch d (row (2^k) i) r → stretch d (row (2^k) j) s →
      hist q r = hist q s → i = j := by
  rw [reads,decodes_iff]
  constructor
  · intro h i j r s same a b eq
    exact h ⟨(i,r),a⟩ ⟨(j,s),b⟩ same eq
  intro h x y same eq
  exact h _ _ _ _ same x.property y.property eq

theorem intact {q D : ℕ} (ok : preserves q D) : works q := by
  intro k hk
  have uncut (s : Finset ℕ) : stretch 0 s s := by simp [stretch,scattered]
  have raw : survives (2^k) 0 (view k) := by
    intro i j r _ a b
    exact exact_list (q:=4*2^k+2) (lower hk) (by omega)
      (by have := lower hk; omega) a b rfl
  apply (decodes_iff ..).mpr
  intro i j prime eq
  exact (reads_iff ..).mp (ok k 0 hk (Nat.zero_le _) raw)
    i j _ _ prime (uncut _) (uncut _) eq

theorem no_new_tie {v u k d : ℕ} (pv : 1 ≤ v) (odd : Odd u) (big : 5 ≤ u)
    (hk : 1 ≤ k) (budget : d+2 < 2*2^v)
    {i j : Model} {r s : Finset ℕ} (hr : stretch d (row (2^k) i) r)
    (hs : stretch d (row (2^k) j) s) (same : hist (2^v*u) r = hist (2^v*u) s) :
    i = j ∨ r = s := by
  by_cases small : d < 2*2^k
  · exact Or.inl (recover pv odd big hk small budget hr hs same)
  right
  have wide : 5*2^v ≤ 2^v*u := by rw [mul_comm 5]; exact Nat.mul_le_mul_left _ big
  have large : 4*2^k+1 < 2^v*u := by omega
  exact faithful large (hr.1.1.trans sdiff_subset) (hs.1.1.trans sdiff_subset) same

theorem classify (v u D : ℕ) (odd : Odd u) :
    preserves (2^v*u) D ↔ 1 ≤ v ∧ 5 ≤ u ∧ D+2 < 2*2^v := by
  constructor
  · intro ok
    obtain ⟨pv,big⟩ := (Seven.classify v u odd).mp (intact ok)
    refine ⟨pv,big,?_⟩
    by_contra! room
    obtain ⟨k,_,hk,d,prime,r,s,a,b,_,_,_,eq⟩ := late_collision pv odd room 0
    have raw : survives (2^k) D (view k) := by
      intro i j x _ h g
      exact exact_list (q:=4*2^k+2) (lower (by omega)) (by omega) d h g rfl
    exact (by decide : (0:Model) ≠ 2)
      ((reads_iff ..).mp (ok k D (by omega) le_rfl raw) 0 2 _ _ prime a b eq)
  rintro ⟨pv,big,h⟩ k d hk b raw
  apply (reads_iff ..).mpr
  intro i j r s prime hr hs same
  rcases no_new_tie pv odd big hk (by omega) hr hs same with good|rfl
  · exact good
  exact raw i j _ prime hr hs

theorem raw_every (D : ℕ) :
    (∀ k : ℕ, 1 ≤ k → survives (2^k) D (view k)) ↔ D < 14 := by
  classical
  have four_open : ¬closed 2 := fun h => h.1 (by decide)
  constructor
  · intro h
    have four := (with_primes (k:=2) (by decide) D).mp (h 2 (by decide))
    rw [ite_eq_right four_open] at four
    exact four
  intro small k hk
  by_cases one : k = 1
  · subst k; exact Seven.short _
  apply (with_primes (by omega) _).mpr
  by_cases two : k = 2
  · subst k
    rw [ite_eq_right four_open]
    exact small
  have h : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k by omega)
  split <;> omega

theorem total (v u D : ℕ) (odd : Odd u) :
    universal (2^v*u) D ↔ 1 ≤ v ∧ 5 ≤ u ∧ D+2 < 2*2^v ∧ D < 14 := by
  constructor
  · intro ok
    have h : preserves (2^v*u) D := by
      intro k d hk le _
      apply (reads_iff ..).mpr
      intro i j r s prime a b eq
      exact (reads_iff ..).mp (ok k hk) _ _ _ _ prime
        ⟨⟨a.1.1,a.1.2.trans le⟩,a.2⟩ ⟨⟨b.1.1,b.1.2.trans le⟩,b.2⟩ eq
    obtain ⟨pv,big,budget⟩ := (classify v u D odd).mp h
    refine ⟨pv,big,budget,(raw_every D).mp ?_⟩
    intro k hk i j r same a b
    exact (reads_iff ..).mp (ok k hk) i j r r same a b rfl
  rintro ⟨pv,big,budget,raw⟩ k hk
  exact (classify v u D odd).mpr ⟨pv,big,budget⟩ k D hk le_rfl ((raw_every D).mpr raw k hk)

theorem least {v D : ℕ} (pv : 1 ≤ v) (l : 2^v ≤ D+2) (r : D+2 < 2*2^v) :
    IsLeast {q | 0 < q ∧ preserves q D} (2^v*5) := by
  refine ⟨⟨by positivity,(classify v 5 D (by decide)).mpr ⟨pv,by decide,r⟩⟩,?_⟩
  rintro q ⟨pos,h⟩
  obtain ⟨w,u,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  obtain ⟨_,big,budget⟩ := (classify w u D odd).mp h
  have tgt : v ≤ w := by
    by_contra! bad
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show w+1 ≤ v by omega)
    rw [pow_succ] at h'
    omega
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) tgt) big
end LostDigits

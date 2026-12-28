import BitCost

namespace OneCount

def close (r a b : ℕ) := a ≤ b+r ∧ b ≤ a+r
def clash (e t r : ℕ) (i j : Row) :=
  (¬available e i t ∧ ¬available e j t) ∨
    ∃ a b,picks e i t a ∧ picks e j t b ∧ close (2*r) a b
def wins (e t r : ℕ) :=
  ¬clash e t r A B ∧ ¬clash e t r A C ∧ ¬clash e t r B C
def nearEnd (e t : ℕ) := min t (top e-t)

theorem joint (r a b : ℕ) :
    close (2*r) a b ↔ ∃ y,close r a y ∧ close r b y := by
  unfold close
  constructor
  · intro h
    exact ⟨max (a-r) (b-r),by omega⟩
  · rintro ⟨x,p,q⟩
    omega

theorem complement {e t r : ℕ} {i j : Row} (h : t ≤ top e)
    (cl : clash e t r i j) : clash e (top e-t) r i j := by
  rcases cl with ⟨a,b⟩|⟨a,b,u,v,p⟩
  · exact Or.inl ⟨mt (reflected_exists h i).mpr a,mt (reflected_exists h j).mpr b⟩
  · exact Or.inr ⟨_,_,reflected u h,reflected v h,by unfold close at *;omega⟩

theorem mirror {e t : ℕ} (h : t ≤ top e) (r : ℕ) : wins e t r ↔ wins e (top e-t) r := by
  have both (i j : Row) : clash e t r i j ↔ clash e (top e-t) r i j := by
    refine ⟨complement h,fun p => ?_⟩
    have inv := complement (Nat.sub_le _ _) p
    rwa [Nat.sub_sub_self h] at inv
  unfold wins
  rw [both A B,both A C,both B C]

theorem none_lower {e t : ℕ} (h : t ≤ 2*2^e) (i : Row) :
    available e i t ↔ t ≠ Seven.left (2^e) i := by
  exact ⟨by rintro ⟨k,p⟩;exact ((lower_read h i k).mp p).1,fun ne => ⟨_,witness h i ne⟩⟩

theorem collide {e t : ℕ} (h : t ≤ 2*2^e) (i j : Row) (r : ℕ) :
    clash e t r i j ↔
    (t = Seven.left (2^e) i ∧ t = Seven.left (2^e) j) ∨
    (t ≠ Seven.left (2^e) i ∧ t ≠ Seven.left (2^e) j ∧
      close (2*r) (pop (source (2^e) i t)) (pop (source (2^e) j t))) := by
  rw [clash,none_lower h,none_lower h,not_not,not_not]
  apply or_congr_right
  constructor
  · rintro ⟨a,b,u,v,p⟩
    obtain ⟨x,rfl⟩ := (lower_read h i a).mp u
    obtain ⟨y,rfl⟩ := (lower_read h j b).mp v
    exact ⟨x,y,p⟩
  · rintro ⟨x,y,p⟩
    exact ⟨_,_,witness h i x,witness h j y,p⟩

theorem low {e t : ℕ} (he : 2 ≤ e) (h : t ≤ 2*2^e) (r : ℕ) :
    wins e t r ↔ (t = 2*2^e ∧ 2*r < e) ∨
      (r = 0 ∧ 2^e < t ∧ t < 2*2^e ∧ t%8=1) := by
  obtain ⟨dvd,lo⟩ := zero_mod he
  unfold wins
  rw [collide h A B,collide h A C,collide h B C]
  simp only [Seven.left,source,A,B,C,show (1:Row) ≠ 0 by decide,show (2:Row) ≠ 0 by decide,
    show (2:Row) ≠ 1 by decide,show (0:Row) ≠ 1 by decide,ite_false,ite_true,true_and,
    false_and,eq_self]
  unfold close
  rcases lt_trichotomy t (2^e) with u|u|u
  · rw [ite_eq_right (by omega : ¬ 2^e < t)]
    omega
  · have off : offset t=t := by unfold offset;rw [ite_eq_left (by omega : t%4=0)]
    rw [off]
    omega
  · rw [ite_eq_left u]
    rcases eq_or_lt_of_le h with v|v
    · have off : offset t=t := by unfold offset;rw [ite_eq_left (by omega : t%4=0)]
      have a : t=2^(e+1) := by rw [pow_succ];omega
      rw [off,a,pop_one,pop_before]
      rw [pow_succ] at *
      omega
    · have z := middle r t (by omega)
      unfold separated at z
      omega

theorem exact_price {e t : ℕ} (he : 2 ≤ e) (h : t ≤ top e) (r : ℕ) :
    wins e t r ↔ (nearEnd e t = 2*2^e ∧ 2*r < e) ∨
      (r = 0 ∧ 2^e < nearEnd e t ∧ nearEnd e t < 2*2^e ∧ nearEnd e t%8=1) := by
  have g : nearEnd e t ≤ 2*2^e := by unfold nearEnd top;omega
  rw [←low he g]
  unfold nearEnd
  by_cases a : t ≤ top e-t
  · rw [min_eq_left a]
  · rw [min_eq_right (by omega)]
    exact mirror h r

end OneCount

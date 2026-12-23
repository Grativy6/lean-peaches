import Probe

namespace Window.Narrow
open Window.K Window.Warning Finset

def splitAt (d : ℕ) (rs : List ℕ) := rs ++ rs.map (fun r => r+2^d)

def active (k : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | d+1 => (splitAt d (active k d)).filter (openAt k (d+1))

def choices (k d : ℕ) := (active k d).map fun r => r+2^d

theorem two_halves (r d : ℕ) (lt : r<2^(d+1)) :
    r = r%2^d ∨ r=r%2^d+2^d := by
  rcases lt_or_ge r (2^d) with low | high
  · exact Or.inl (Nat.mod_eq_of_lt low).symm
  · right
    rw [pow_succ] at lt
    rw [Nat.mod_eq_sub_mod high,Nat.mod_eq_of_lt (by omega : r-2^d<2^d)]
    omega

theorem split_iff {d : ℕ} {rs : List ℕ} (small : ∀ r∈rs, r<2^d) (n : ℕ) :
    n∈splitAt d rs ↔ n<2^(d+1) ∧ n%2^d∈rs := by
  rw [splitAt,List.mem_append,List.mem_map]
  constructor
  · rintro (mem|⟨r,mem,rfl⟩)
    · have lt := small n mem
      rw [Nat.mod_eq_of_lt lt,pow_succ]
      exact ⟨by omega,mem⟩
    · have lt := small r mem
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt lt,pow_succ]
      exact ⟨by omega,mem⟩
  · rintro ⟨lt,mem⟩
    rcases two_halves n d lt with e|e
    · exact .inl (e.symm ▸ mem)
    · exact .inr ⟨_,mem,e.symm⟩

theorem active_iff {k : ℕ} (hk : 0<k) (d n : ℕ) :
    n∈active k d ↔ Mixed k d n := by
  induction d generalizing n with
  | zero =>
    rw [active,List.mem_singleton]
    exact ⟨fun e => e.symm ▸ open_zero hk,fun h => by have := lower h;omega⟩
  | succ d ih =>
    rw [active,List.mem_filter,split_iff (fun r mem => lower ((ih r).mp mem)) n, ih]
    constructor
    · rintro ⟨⟨lt,_⟩,t⟩
      exact (test_exact lt).mp t
    · intro h
      exact ⟨⟨lower h,parent h⟩,(test_exact (lower h)).mpr h⟩

theorem active_lt {k : ℕ} (hk : 0<k) {d n : ℕ} (mem : n∈active k d) : n<2^d :=
  lower ((active_iff hk _ _).mp mem)

theorem distinct {k : ℕ} (hk : 0<k) (d : ℕ) : (active k d).Nodup := by
  induction d with
  | zero => simp [active]
  | succ d ih =>
    rw [active,splitAt]
    apply List.Nodup.filter
    rw [List.nodup_append]
    refine ⟨ih,ih.map (fun _ _ eq => Nat.add_right_cancel eq),?_⟩
    intro r hr n mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    have := active_lt hk hr
    omega

theorem narrow {k : ℕ} (hk : 0<k) (d : ℕ) :
    (active k d).length ≤ min k (2^d) := by
  rw [←List.toFinset_card_of_nodup (distinct hk d)]
  apply le_min
  · apply width (d:=d)
    intro r hr
    exact (active_iff hk _ _).mp (List.mem_toFinset.mp hr)
  · rw [←card_range (2^d)]
    exact card_le_card (fun _ h => mem_range.mpr (active_lt hk (List.mem_toFinset.mp h)))

theorem bands {k : ℕ} (hk : 0<k) {d n : ℕ} (mem : n∈choices k d) :
    2^d≤n ∧ n<2^(d+1) := by
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp mem
  have := active_lt hk h
  rw [pow_succ]
  omega

theorem include_hit {k n d : ℕ} (hk : 0<k) (hit : Extra n k)
    (lo : 2^d≤n) (hi : n<2^(d+1)) : n∈choices k d := by
  have e := (two_halves n d hi).resolve_left
    (by have := Nat.mod_lt n (Nat.two_pow_pos d);omega)
  exact List.mem_map.mpr ⟨_,(active_iff hk _ _).mpr (hit_mixed hk hit lo),e.symm⟩

end Window.Narrow

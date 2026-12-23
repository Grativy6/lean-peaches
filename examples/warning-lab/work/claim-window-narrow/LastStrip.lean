import Findings

namespace Window.Narrow
open Window.K Window.Warning

-- N slots in each class, indexed from 0. The first k+1 replies
-- already live in the cache. Only ask for an exact-power bit after that.
def fresh (k d N r : ℕ) :=
  (List.range (N-(k+1))).map fun i => r+2^d*((k+1)+i)

def flags (k d N : ℕ) (g : ℕ → Bool) (c : Cache) :=
  c.vals.map Prod.snd ++ (fresh k d N c.base).map g

def finish (k d N : ℕ) (g : ℕ → Bool) (c : Cache) :=
  ((List.range N).filter fun j =>
     decide (0<j ∧ k<c.base+2^d*j) && (flags k d N g c)[j]?.getD false).map
       fun j => c.base+2^d*j

def sealedRead (k d N : ℕ) (f : ℕ → Tag) (g : ℕ → Bool) :=
  let w := run k f d
  (w.found ++ w.here.flatMap (finish k d N g)).mergeSort

def bell (k n : ℕ) := (sample k n).2
def inside (k d N : ℕ) := sealedRead k d N (sample k) (bell k)

theorem flag_at (k d N r : ℕ) (j : ℕ) (lt : j<N) :
    (flags k d N (bell k) (strip k d r (sample k)))[j]?.getD false =
    bell k (r+2^d*j) := by
  have len : ((strip k d r (sample k)).vals.map Prod.snd).length=k+1 := by simp [strip]
  rw [flags]
  by_cases small : j≤k
  · rw [List.getElem?_append_left (by omega)]
    simp only [strip,List.getElem?_map,List.getElem?_range (by omega : j<k+1)]
    rfl
  · rw [List.getElem?_append_right (by omega),len]
    simp only [strip,fresh,List.getElem?_map,
      List.getElem?_range (by omega : j-(k+1)<N-(k+1))]
    change bell k (r+2^d*(k+1+(j-(k+1))))=_
    rw [Nat.add_sub_of_le (by omega : k+1≤j)]

theorem finish_at (k d N r n : ℕ) :
    n ∈ finish k d N (bell k) (strip k d r (sample k)) ↔
    (∃ j<N, 0<j ∧ n=r+2^d*j) ∧ Extra n k := by
  rw [finish,List.mem_map]
  constructor
  · rintro ⟨j,mem,rfl⟩
    obtain ⟨slot,e⟩ := List.mem_filter.mp mem
    have b := List.mem_range.mp slot
    rw [Bool.and_eq_true,decide_eq_true_eq,flag_at _ _ _ _ _ b,bell,sample_exact] at e
    exact ⟨⟨j,b,e.1.1,rfl⟩,(power_iff _ _).mpr ⟨e.1.2,e.2⟩⟩
  · rintro ⟨⟨j,b,p,rfl⟩,hit⟩
    have h := (power_iff _ _).mp hit
    refine ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr b,?_⟩,rfl⟩
    rw [Bool.and_eq_true,decide_eq_true_eq,flag_at _ _ _ _ _ b,bell,sample_exact]
    exact ⟨⟨p,h.1⟩,h.2⟩

theorem last_band {k : ℕ} (hk : 0<k) (d N n : ℕ) :
    n ∈ (full k d).flatMap (finish k d N (bell k)) ↔
    (2^d≤n ∧ n<2^d*N) ∧ Extra n k := by
  rw [full,List.mem_flatMap]
  constructor
  · rintro ⟨c,mem,z⟩
    obtain ⟨r,a,rfl⟩ := List.mem_map.mp mem
    obtain ⟨⟨j,b,p,rfl⟩,hit⟩ := (finish_at _ _ _ _ _).mp z
    have low := Nat.le_mul_of_pos_right (2^d) p
    have top := Nat.mul_le_mul_left (2^d) (Nat.succ_le_of_lt b)
    rw [Nat.mul_succ] at top
    have := active_lt hk a
    exact ⟨⟨by omega,by omega⟩,hit⟩
  · rintro ⟨⟨l,u⟩,hit⟩
    have a := (active_iff hk _ _).mpr (hit_mixed hk hit l)
    refine ⟨_,List.mem_map.mpr ⟨_,a,rfl⟩,(finish_at _ _ _ _ _).mpr ⟨?_,hit⟩⟩
    exact ⟨n/2^d,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rwa [Nat.mul_comm]),
      Nat.div_pos l (Nat.two_pow_pos _),(Nat.mod_add_div _ _).symm⟩

theorem inside_iff {k N : ℕ} (hk : 0<k) (pos : 0<N) (d n : ℕ) :
    n∈inside k d N ↔ n<2^d*N ∧ Extra n k := by
  have h := Nat.le_mul_of_pos_right (2^d) pos
  simp only [inside,sealedRead,List.mem_mergeSort,List.mem_append,here_full,
    found_exact hk,last_band hk]
  constructor
  · rintro (⟨l,ex⟩|⟨⟨_,l⟩,ex⟩) <;> exact ⟨by omega,ex⟩
  · rintro ⟨u,ex⟩
    rcases lt_or_ge n (2^d) with l|l
    · exact .inl ⟨l,ex⟩
    · exact .inr ⟨⟨l,u⟩,ex⟩

end Window.Narrow

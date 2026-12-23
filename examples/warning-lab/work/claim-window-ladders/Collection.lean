import Extract
namespace Window.Rung
open Window.K Window.Warning Window.Census Window.Samples

theorem tree_chart {k B a r c f : ℕ} (hk : 0<k) (small : r < stride k.log2 a)
    (ok : tree k k.log2 B 0 f a r = some c) :
    Chart k B a r c (gather k B f a r) := by
  induction f generalizing a r c with
  | zero =>
    rw [tree] at ok
    rw [gather,ok]
    exact singleton_chart hk small ok
  | succ f ih =>
    rw [tree] at ok
    rw [gather]
    cases e : check k k.log2 a r B 0 with
    | some v =>
      rw [e] at ok
      have eq : v=c := Option.some.inj ok
      subst v
      exact singleton_chart hk small e
    | none =>
      rw [e] at ok
      obtain ⟨u,v,hu,hv,rfl⟩ := combine_eq ok
      have double : stride k.log2 (a+1) = stride k.log2 a*2 := Nat.pow_succ _ _
      exact Window.Rung.fork (ih (by rw [double];omega) hu) (ih (by rw [double];omega) hv)

structure Initial (k B i c : ℕ) (xs : List Seed) : Prop where
  ok : Ready k B xs
  price : load xs = c
  contains (n : ℕ) (small : n%2^k.log2 < i) (zero : 2^B ∣ ways n k) :
    ∃ s ∈ xs, Fits k s n

theorem initial {k B i c : ℕ} (hk : 0<k) (endAt : i ≤ 2^k.log2)
    (ok : harvest k B 0 i = some c) : Initial k B i c (allFrom k B i) := by
  induction i generalizing c with
  | zero =>
    rw [harvest] at ok
    obtain rfl := Option.some.inj ok
    exact ⟨by simp [allFrom,Ready],rfl,by intros;omega⟩
  | succ i ih =>
    rw [harvest] at ok
    obtain ⟨u,v,hu,hv,rfl⟩ := combine_eq ok
    have l := ih (by omega) hu
    have r := tree_chart hk (show i < stride k.log2 0 from endAt) hv
    rw [allFrom]
    refine ⟨ready_append l.ok r.ok,?_,?_⟩
    · rw [load,List.map_append,List.sum_append]
      exact congrArg₂ (· + ·) l.price r.price
    intro n small zero
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ small) with eq|lt
    · have e : i+stride k.log2 0*(n/2^k.log2)=n := by
        rw [←eq]
        exact Nat.mod_add_div _ _
      obtain ⟨s,hs,z⟩ := r.contains (n/2^k.log2) (by rw [e];exact zero)
      rw [e] at z
      exact ⟨s,List.mem_append_right _ hs,z⟩
    · obtain ⟨s,hs,z⟩ := l.contains _ lt zero
      exact ⟨s,List.mem_append_left _ hs,z⟩

theorem complete {k B c : ℕ} (hk : 0<k) (ok : forest k B 0 = some c) :
    Ready k B (seeds k B) ∧ load (seeds k B) = c ∧
    ∀ n, 2^B ∣ ways n k → ∃ s ∈ seeds k B, Fits k s n := by
  have h := initial hk le_rfl ok
  exact ⟨h.ok,h.price,fun n => h.contains n (Nat.mod_lt _ (Nat.two_pow_pos _))⟩

end Window.Rung

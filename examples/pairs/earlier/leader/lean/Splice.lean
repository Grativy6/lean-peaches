import Limit
namespace TwoDesks

def onlyOne (N : Nat) (c : Code) :=
  ∀ i j, i<N → j<N → lone N c i → lone N c j → i=j
def third (N : Nat) (a b : Code) (i : Nat) :=
  ∃ x y, x<N ∧ y<N ∧ x≠y ∧ x≠i ∧ y≠i ∧
    ∀ z < N, (a x = a z ∧ b y = b z) ↔ z=i
def risk (N : Nat) (a b : Code) :=
  ∀ i j u, i<j → j<u → u<N → third N a b i ∨ third N a b j ∨ third N a b u

variable {N k t h d m i : Nat} {a b c : Code}
theorem lone_cost (l : lone N c i) : count c N (c i) ≤ 1 := by
  apply once
  intro x y s r u v
  have := l x (by omega) u
  have := l y r v
  omega

theorem one_max (p : 2 ≤ d) (size : small N ((N-1)/d+1) c)
    (cap : bounded N d c) : onlyOne N c := by
  intro i j hi hj x y
  by_cases e : c i = c j
  · exact y i hi e
  have h := holes size cap (size i hi) (size j hj) e (lone_cost x) (lone_cost y)
  rw [Nat.succ_mul] at h
  have := Nat.div_mul_le_self (N-1) d
  omega

theorem third_iff (s : separates N a b) (hi : i < N) :
    third N a b i ↔ ¬lone N a i ∧ ¬lone N b i := by
  constructor
  · rintro ⟨x,y,l,r,_,u,v,e⟩
    obtain ⟨g,f⟩ := (e i hi).mpr rfl
    exact ⟨fun h => u (h x l g),fun h => v (h y r f)⟩
  · rintro ⟨x,y⟩
    unfold lone at x y
    simp only [Classical.not_forall] at x y
    obtain ⟨v,l,g,w⟩ := x
    obtain ⟨u,r,f,z⟩ := y
    have ne : v ≠ u := by
      rintro rfl
      exact w (s _ _ l hi g f)
    refine ⟨v,u,l,r,ne,w,z,?_⟩
    intro j h
    rw [g,f]
    exact ⟨fun o => (s _ _ hi h o.1 o.2).symm,fun e => e ▸ ⟨rfl,rfl⟩⟩

theorem triple (s : separates N a b) (x : onlyOne N a) (y : onlyOne N b) :
    risk N a b := by
  intro i j u ij ju un
  have hn : j<N := by omega
  have im : i<N := by omega
  rw [third_iff s im,third_iff s hn,third_iff s un]
  have ax : lone N a i → ¬lone N a j := fun r w => Nat.ne_of_lt ij (x i j im hn r w)
  have bx : lone N a j → ¬lone N a u := fun r w => Nat.ne_of_lt ju (x j u hn un r w)
  have cx : lone N a i → ¬lone N a u := fun r w => Nat.ne_of_lt (Nat.lt_trans ij ju) (x i u im un r w)
  have ay : lone N b i → ¬lone N b j := fun r w => Nat.ne_of_lt ij (y i j im hn r w)
  have by' : lone N b j → ¬lone N b u := fun r w => Nat.ne_of_lt ju (y j u hn un r w)
  have cy : lone N b i → ¬lone N b u := fun r w => Nat.ne_of_lt (Nat.lt_trans ij ju) (y i u im un r w)
  grind

theorem unavoidable (room : k+t < N) (pos : 0 < k)
    (repeats : 2 ≤ N-(k+t)) (short : 2*(N-(k+t)) ≤ N)
    (v : vote N k t a) (s : seating N (k+t+1) b)
    (low : small N (charge N (N-(k+t))) a)
    (high : small N (BlindReview.minimum N (k+t+1)) b) : risk N a b := by
  apply triple (joint room pos v s)
  · have cap := ballot_capacity (by omega : 0 < N-(k+t)) ((vote_iff room pos).mp v)
    simp only [charge,width,short,ite_true] at low cap
    exact one_max repeats low cap
  · have a := (seating_iff room).mp s
    unfold BlindReview.minimum at high
    rw [show N+1-(k+t+1)=N-(k+t) by omega] at a high
    have q : 2 ≤ N/(N-(k+t)) := (Nat.le_div_iff_mul_le (by omega)).mpr short
    exact one_max q high (seat_capacity (by omega) (by omega) a)
end TwoDesks

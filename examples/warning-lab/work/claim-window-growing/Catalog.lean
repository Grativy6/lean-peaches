import NextExponent

namespace Window.Growing
open Window.K Window.Warning Window.Meters

variable {m u v r n x y b d L N P Q : ℕ} {xs ys : List ℕ}

def Listed (p : ℕ) (rs : List ℕ) (n : ℕ) := ∃ a∈rs, n ≡ a [MOD p]

-- Supply the two integer weights. Check their four reductions.
def Weights (P Q u v : ℕ) :=
  u%P=1 ∧ u%Q=0 ∧ v%P=0 ∧ v%Q=1

def combine (P Q u v : ℕ) (xs ys : List ℕ) : List ℕ :=
  xs.flatMap fun a => ys.map fun b => (u*a+v*b)%(P*Q)

theorem listed_joint (cop : Nat.Coprime P Q) (large : 1<P) (wide : 1<Q)
    (price : Weights P Q u v)
    (first : Listed P xs n) (second : Listed Q ys n) :
    Listed (P*Q) (combine P Q u v xs ys) n := by
  obtain ⟨a,mem,eq⟩ := first
  obtain ⟨c,mt,matchQ⟩ := second
  refine ⟨_,List.mem_flatMap.mpr ⟨a,mem,List.mem_map.mpr ⟨c,mt,rfl⟩⟩,?_⟩
  apply Nat.ModEq.trans _ (Nat.mod_modEq _ _).symm
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  obtain ⟨l,h,e,w⟩ := price
  have a0 : u ≡ 1 [MOD P] := l.trans (Nat.mod_eq_of_lt large).symm
  have b0 : u ≡ 0 [MOD Q] := h.trans (Nat.zero_mod _).symm
  have c0 : v ≡ 0 [MOD P] := e.trans (Nat.zero_mod _).symm
  have d0 : v ≡ 1 [MOD Q] := w.trans (Nat.mod_eq_of_lt wide).symm
  constructor
  · apply eq.trans
    symm
    simpa using (a0.mul_right a).add (c0.mul_right c)
  · apply matchQ.trans
    symm
    simpa using (b0.mul_right a).add (d0.mul_right c)

def follows (p start a : ℕ) := start+(a+(p-start%p))%p

theorem follows_min (hp : 0<P) (e : n ≡ r [MOD P]) (lo : x≤n) :
    follows P x r≤n := by
  have u : n-x ≡ r+(P-x%P) [MOD P] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl x)
    rw [Nat.sub_add_cancel lo,Nat.add_assoc]
    have next : (P-x%P)+x ≡ 0 [MOD P] := by
      have a := (Nat.mod_modEq x P).symm.add_left (P-x%P)
      rw [Nat.sub_add_cancel (Nat.mod_lt _ hp).le] at a
      exact a.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    exact e.trans (by simpa using next.symm.add_left r)
  have z := Nat.mod_le (n-x) P
  rw [show (n-x)%P=(r+(P-x%P))%P from u] at z
  unfold follows
  omega

def delayed (p first last : ℕ) (rs : List ℕ) :=
  rs.all fun r => decide (last≤follows p first r)

theorem after_gap (hp : 0<P) (h : Listed P xs n)
    (entry : x≤n) (test : delayed P x y xs=true) : y≤n := by
  obtain ⟨r,t,a⟩ := h
  exact (of_decide_eq_true (List.all_eq_true.mp test r t)).trans (follows_min hp a entry)

theorem count_at (n k : ℕ) : (along n k).2=ways n k := by rw [along_exact]

def crossesAt (b L lo hi : ℕ) := decide
  ((along (lo-1) 24).2≤2^b ∧ 2^b+2^(b-L)≤(along hi 24).2)

theorem no_room (hp : 0<P) (e : Echo 24 m L n b) (h : Listed P xs n)
    (edge : crossesAt b L x y=true) (gap : delayed P x y xs=true) : False := by
  rw [crossesAt,decide_eq_true_eq,count_at,count_at] at edge
  have l : x≤n := by
    by_contra! low
    exact e.2.2.1.not_ge ((ways_mono_runs 24 n (x-1) (by omega)).trans edge.1)
  have r := after_gap hp h l gap
  exact (echo_front e).gap.not_ge (edge.2.trans (ways_mono_runs _ _ _ r))

end Window.Growing

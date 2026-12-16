import Removal

namespace Ladder
open Mixed ExactCut MissingReply

variable {m g p q r : ℕ} {xs ys : List ℕ}

def assembled (m g : ℕ) (xs : List ℕ) :=
  ∃ p q i j k ys, (∀ x ∈ ys, extra m x) ∧ 4*(p+q)+i+j+k+2*ys.length = g ∧
      xs.Perm (twins m p q ++ pieces m i j k ys)

theorem complete_groups (hm : 4 ≤ m)
    (len : xs.length = 4*g)
    (a : xs.count 1 + (xs.count (2*m) + charge (high m) xs) = g)
    (b : xs.count (4*m) + (xs.count (2*m+1) + charge (low m) xs) = g)
    (n : g ≤ xs.count m + xs.count (3*m))
    (s : g ≤ xs.count (3*m+1) + xs.count (m+1)) : Tight m g xs := by
  have size : 3 ≤ m := by omega
  have cost := total size xs
  obtain ⟨u,v,w,z⟩ := unpack size xs
  have cap := bound (used m) xs
  constructor <;> omega

theorem insert_twins (hm : 4 ≤ m) (ok : Rule m r ys) (split : xs.Perm (twins m p q ++ ys)) :
    Checks m (4*(p+q)+r) xs ∧ 4*(p+q)+r ≤ endCount m xs := by
  let g := 4*(p+q)+r
  have h := loads hm p q
  have sum (x : ℕ) : xs.count x = (twins m p q).count x + ys.count x :=
    (split.count_eq _).trans List.count_append
  have co (P : ℕ → Prop) : charge P xs = charge P (twins m p q) + charge P ys :=
    (perm_count split).trans (add_count ..)
  obtain ⟨l,u⟩ := sides hm h
  have len : xs.length = 4*g := by
    rw [split.length_eq,List.length_append,h.length,ok.length]; unfold g;ring
  have en : g ≤ endCount m xs := by
    have en := ok.atEnds
    unfold g endCount
    rw [sum 1,sum (4*m),h.a,h.b]
    omega
  refine ⟨⟨len,?_,?_,?_,?_,?_,?_,?_,?_⟩,en⟩
  · apply complete_groups hm len
    · have a := ok.front
      rw [sum 1,sum (2*m),co,u,h.a,h.c]
      unfold g; omega
    · have b := ok.back
      rw [sum (4*m),sum (2*m+1),co,l,h.b,h.d]
      unfold g;omega
    · rw [sum m,sum (3*m),ok.leftQ,h.u,h.toRight]
      unfold g;omega
    rw [sum (3*m+1),sum (m+1),ok.rightQ,h.v,h.toLeft]
    unfold g;omega
  · rw [co,l,sum,h.c]
    exact Nat.add_le_add_left ok.payLow _
  · rw [co,u,sum,h.d]
    exact Nat.add_le_add_left ok.payHigh _
  · rw [sum m,sum (2*m-1),h.u,h.l₁,ok.leftQ];omega
  · rw [sum m,sum (3*m+2),h.u,h.l₂,ok.leftQ];omega
  · rw [sum (3*m+1),sum (2*m+2),h.v,h.r₁,ok.rightQ];omega
  · rw [sum (3*m+1),sum (m-1),h.v,h.r₂,ok.rightQ];omega
  intro t _ _
  unfold edge
  unfold g endCount at en
  omega

theorem build (hm : 4 ≤ m) (b : assembled m g xs) : Checks m g xs ∧ g ≤ endCount m xs := by
  obtain ⟨p,q,i,j,k,zs,h,cost,eq⟩ := b
  have sum : charge (low m) zs + charge (high m) zs = zs.length := by
    rw [←extra_count,all_count _ _ h]
  have ok := (picked hm h i j k).rule
  rw [sum] at ok
  rw [show g = 4*(p+q)+(i+j+k+2*zs.length) by omega]
  exact insert_twins hm ok eq

theorem characterization (hm : 4 ≤ m) :
    assembled m g xs ↔ Checks m g xs ∧ g ≤ endCount m xs :=
  ⟨build hm,fun h => decompose hm h.1 h.2⟩

theorem below_threshold {n e f : ℕ} (hm : 4 ≤ m) (even : m=2*n+2)
    (small : gap e f < 2*m-5) :
    (solves m (m+1) xs e f ∧ xs.length = 4*gap e f) ↔ assembled m (gap e f) xs := by
  rw [classification hm,characterization hm]
  exact ⟨fun h => ⟨h,by simpa only [Nat.div_eq_of_lt small,Nat.sub_zero] using lower hm even h⟩,
    And.left⟩

theorem sixteen (xs : List ℕ) :
    (solves 16 17 xs 1 1 ∧ xs.length = 16) ↔ assembled 16 4 xs :=
  below_threshold (m:=16) (n:=7) (e:=1) (f:=1) (by decide) (by decide) (by decide)

theorem first_escape {n : ℕ} (hm : 4 ≤ m) (even : m=2*n+2) :
    ¬assembled m (2*m-5) (pattern m n) := by
  intro b
  have h := (build hm b).2
  rw [(pattern_ok hm even).2] at h
  omega
end Ladder

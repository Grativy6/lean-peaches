import Slide

namespace Ladder
open ExactCut Mixed Seven MissingReply Finset
variable {m g e f : ℕ} {xs : List ℕ} {r t : Finset ℕ}

theorem ends_case (hm : 4 ≤ m) (chk : Checks m g xs)
    (hr : exactLoss (row m 0) r (m+1)) (ht : exactLoss (row m 2) t (m+1))
    (p : m ∈ r ↔ m ∈ t) (q : 3*m+1 ∈ r ↔ 3*m+1 ∈ t)
    (cover : covers (endsOnly m) r t) : g ≤ charge (diff r t) xs := by
  obtain ⟨a,b⟩ := ends hm chk
  have one := chk.left
  have two := chk.right
  have pay (x : ℕ) (l : 1 < x) (u : x < 4*m) (dx : diff r t x)
      (enough : g ≤ xs.count 1 + xs.count (4*m) + xs.count x) : g ≤ charge (diff r t) xs := by
    have hit : charge (fun y => y=1 ∨ y=4*m ∨ y=x) xs ≤ charge (diff r t) xs := by
      apply mono
      rintro y (a|b|c)
      · exact cover _ (Or.inl a)
      · exact cover _ (Or.inr b)
      rwa [c]
    rw [split_count,split_count,Mixed.single] at hit <;> omega
  by_cases z : diff r t (2*m)
  · exact pay _ (by omega) (by omega) z (by omega)
  by_cases w : diff r t (2*m+1)
  · exact pay _ (by omega) (by omega) w (by omega)
  obtain ⟨u,v,hu,hv,lo,hi⟩ := interior hm hr ht p q z w
  obtain ⟨l,h,d⟩ := chk.grid v lo hi
  rcases slide hm lo hi hu hv with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · exact four cover (by omega) (by omega) (by omega) x y l
  · exact four cover (by omega) (by omega) (by omega) x y h
  exact four cover (by omega) (by omega) (by omega) x y d

theorem ac (hm : 4 ≤ m) (chk : Checks m g xs)
    (hr : exactLoss (row m 0) r (m+1)) (ht : exactLoss (row m 2) t (m+1))
    (p : m ∈ r ↔ m ∈ t) (q : 3*m+1 ∈ r ↔ 3*m+1 ∈ t) : g ≤ charge (diff r t) xs := by
  have size : 3 ≤ m := by omega
  have l := chk.groups.ll
  have h := chk.groups.rr
  have a := chk.left
  have b := chk.right
  rcases outer_cases size hr ht p q with k|k|k|k|k
  · exact ends_case hm chk hr ht p q k
  · apply le_trans _ (mono k _)
    unfold centerWith
    rw [split_count,split_count,Mixed.single] <;> omega
  · apply le_trans _ (mono k _)
    unfold centerWith
    rw [split_count,split_count,Mixed.single] <;> omega
  · exact ((unpack size xs).2.1.trans h).symm.le.trans (mono k _)
  exact ((unpack size xs).1.trans l).symm.le.trans (mono k _)

theorem sufficient (hm : 4 ≤ m) (chk : Checks m g xs) : distance m g xs := by
  intro i j r t hr ht ne
  by_cases p : m ∈ r ↔ m ∈ t
  · by_cases q : 3*m+1 ∈ r ↔ 3*m+1 ∈ t
    · have size : 2 ≤ m := by omega
      have eq : i=1 ↔ j=1 := by
        rw [←noB size (by omega) hr,←noB size (by omega) ht,p,q]
      have cases : (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) :=
        (by decide : ∀ i j : Model, (i=1 ↔ j=1) → i ≠ j →
          (i=0 ∧ j=2) ∨ (i=2 ∧ j=0)) i j eq ne
      rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ac hm chk hr ht p q
      rw [Mixed.flip]
      exact ac hm chk ht hr p.symm q.symm
    exact corner hm chk hr ht ne (Or.inr q)
  exact corner hm chk hr ht ne (Or.inl p)

theorem classification (hm : 4 ≤ m) :
    (solves m (m+1) xs e f ∧ xs.length = 4 * gap e f) ↔ Checks m (gap e f) xs :=
  ⟨fun h => necessary hm h.1 h.2,fun chk => ⟨distance_iff.mpr (sufficient hm chk),chk.length⟩⟩
end Ladder

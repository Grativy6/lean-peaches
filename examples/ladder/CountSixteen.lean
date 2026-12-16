import Sixteen

namespace Ladder
open Mixed ExactCut MissingReply Finset
variable {m : ℕ}

theorem apart_double (hm : 4 ≤ m) : Disjoint (catalogue m 4) (doubles m) := by
  rw [disjoint_left]
  intro z a b
  let xs := z.toList
  rw [←Multiset.coe_toList z] at a b
  obtain ⟨x,y,h,g,t⟩ := in_double.mp b
  have len : (spareList m xs).length = 2 :=
    ((show (spareList m xs).Perm (spareList m (eight m x ++ eight m y)) from
      t.filter _).trans (two_again hm h g)).length_eq
  rcases (in_catalogue (by decide : 2 ≤ 4) xs).mp a with ⟨i,j,k,_,e⟩|⟨i,j,k,u,l,_,e⟩
  · have eq : (spareList m xs).Perm (spareList m (clean m i j k)) := e.filter _
    rw [no_landmarks hm] at eq
    simp [eq.length_eq] at len
  have read := read_back (i:=i) (j:=j) (k:=k) hm [u] (by simp [l])
  have eq : (spareList m xs).Perm (spareList m (pieces m i j k [u])) := by
    have t' : xs.Perm (pieces m i j k [u]) := by simpa [pieces,blocks] using e
    exact t'.filter _
  have sz := (eq.trans read).length_eq
  simp [sz] at len

theorem nonstandard (hm : 4 ≤ m) :
    (relay m).count m = 3 ∧ (reverseRelay m).count m = 4 ∧
      (reverseRelay m).count (3*m+1) = 3 := by
  simp (disch := omega) [relay,reverseRelay,rest,rails]

theorem odd_count (hm : 4 ≤ m) : (oddTwo m).card = 2 := by
  apply card_pair
  intro eq
  have e := (Multiset.coe_eq_coe.mp eq).count_eq m
  have q := nonstandard hm
  omega

theorem apart_odd (hm : 4 ≤ m) : Disjoint (regular m) (oddTwo m) := by
  rw [disjoint_left]
  intro z a b
  rw [←Multiset.coe_toList z] at a b
  obtain ⟨i,j,k,zs,h,v,e⟩ := in_regular.mp a
  have r := (picked hm h i j k).perm e.symm
  have size : charge (low m) zs + charge (high m) zs = zs.length := by
    rw [←extra_count,all_count _ _ h]
  have p := r.leftQ
  have q := r.rightQ
  have w := nonstandard hm
  rcases in_twins.mp b with t|t
  · rw [t.count_eq] at p;omega
  rw [t.count_eq] at q;omega

theorem formula (hm : 4 ≤ m) :
    (roster m).card = 15 + 6*(4*m-8) + (4*m-8)*(4*m-7)/2 + 2 := by
  have size : 3 ≤ m := by omega
  have pair := order_count (others m)
  rw [count_others size] at pair
  have d : (doubles m).card = (4*m-8)*(4*m-7)/2 := by
    rw [doubles,card_image_of_injOn (inject hm),show 4*m-7 = (4*m-8)+1 by omega,
      Nat.mul_add,Nat.mul_one]
    omega
  rw [roster,card_union_of_disjoint (apart_odd hm),regular,
    card_union_of_disjoint (apart_double hm),Mixed.count size,odd_count hm,d,
    show (triples 4).card=15 by decide +kernel,show (triples (4-2)).card=6 by decide +kernel]

theorem complete {n : ℕ} (hm : 6 ≤ m) (even : m=2*n+2) (xs : List ℕ) :
    (xs : Multiset ℕ) ∈ roster m ↔ solves m (m+1) xs 1 1 ∧ xs.length = 16 := by
  rw [in_roster]
  exact (below_threshold (e:=1) (f:=1) (by omega : 4 ≤ m) even (by unfold gap;omega)).symm

theorem six_visits :
    (roster 16).card = 1949 ∧ ∀ xs : List ℕ,
    (xs : Multiset ℕ) ∈ roster 16 ↔ solves 16 17 xs 1 1 ∧ xs.length = 16 :=
  ⟨(formula (m:=16) (by decide)).trans (by decide),complete (n:=7) (by decide) (by decide)⟩
end Ladder

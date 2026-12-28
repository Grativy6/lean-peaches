import TightSlots

namespace Slips

def keep (q : Nat) (f : Word) (i : Nat) :=
  (List.range q).filter (fun t => f (i*q+t)==i)
def fee (q : Nat) (f : Word) (i : Nat) := q-(keep q f i).length
def sum : Nat → Word → Nat
  | 0, _ => 0
  | k+1,h => sum k h + h k
def cost (p q : Nat) (f : Word) := sum p (fee q f)

variable {n p q s r i j t : Nat} {f g : Word}

theorem member : t ∈ keep q f i ↔ t<q ∧ f (i*q+t)=i := by
  simp [keep]

def tags (q : Nat) (f g : Word) (i : Nat) := (keep q f i).map (fun t => g (i*q+t))

theorem clean (W : works (p*q) q s r f g) (I : i<p) :
    (tags q f g i).Nodup ∧ tags q f g i ⊆ List.range r := by
  obtain ⟨_,R,_,H⟩ := W
  have B := (complete_iff _ _ _).mp H
  constructor
  · have D : (keep q f i).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ D
    intro t u T U N E
    rcases member.mp T with ⟨L,X⟩
    rcases member.mp U with ⟨K,Y⟩
    exact N (Nat.add_left_cancel (B _ _ (inside I L) (inside I K) (X.trans Y.symm) E))
  · intro x A
    obtain ⟨t,T,rfl⟩ := List.mem_map.mp A
    exact List.mem_range.mpr (R _ (inside I (member.mp T).1))

theorem local_cap (W : works (p*q) q s r f g) (I : i<p) :
    (keep q f i).length≤r := by
  obtain ⟨D,S⟩ := clean W I
  simpa only [tags,List.length_map,List.length_range] using D.length_le_of_subset S

theorem paid (W : works (p*q) q s r f g) (I : i<p) (F : (keep q f i).length=r)
    (J : j<p) (T : t<q) (E : f (j*q+t)=i) : j=i := by
  obtain ⟨D,S⟩ := clean W I
  have Y : g (j*q+t) ∈ tags q f g i := by
    apply Decidable.byContradiction
    intro A
    have Z := List.nodup_cons.mpr (And.intro A D)
    have K : g (j*q+t) :: tags q f g i ⊆ List.range r := by
      intro x H
      rcases List.mem_cons.mp H with e|e
      · exact e.symm ▸ List.mem_range.mpr (W.2.1 _ (inside J T))
      · exact S e
    have B := Z.length_le_of_subset K
    simp only [tags,List.length_cons,List.length_map,List.length_range,F] at B
    omega
  obtain ⟨b,B,A⟩ := List.mem_map.mp Y
  have U := (complete_iff _ _ _).mp W.2.2.2 _ _ (inside I (member.mp B).1) (inside J T)
    ((member.mp B).2.trans E.symm) A
  have := (member.mp B).1
  rcases Nat.lt_trichotomy i j with L|L|L
  · have := step L q;omega
  · exact L.symm
  · have := step L q;omega

theorem tally {h : Word} {d : Nat} (H : ∀ i,i<n → d≤h i) :
    n*d≤sum n h ∧ (sum n h≤n*d → ∀ i,i<n → h i=d) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    obtain ⟨A,B⟩ := ih (fun _ L => H _ (by omega))
    have Z := H n (by omega)
    rw [sum,Nat.succ_mul]
    refine ⟨by omega,?_⟩
    intro U i I
    by_cases E : i=n
    · rw [E];omega
    exact B (by omega) i (by omega)

theorem fee_min (W : works (p*q) q s r f g) (I : i<p) : q-r≤fee q f i :=
  Nat.sub_le_sub_left (local_cap W I) _

theorem edits (W : works (p*q) q s r f g) : p*(q-r)≤cost p q f :=
  (tally (fun _ I => fee_min W I)).1

theorem changed (W : works (p*q) q s r f g) (L : r<q) (K : cost p q f≤p*(q-r))
    (I : i<p) : ∃ t,t<q ∧ p≤f (i*q+t) := by
  have E (j) (J : j<p) : (keep q f j).length=r := by
    have D := (tally (fun _ U => fee_min W U)).2 K j J
    unfold fee at D
    omega
  classical
  apply Classical.byContradiction
  intro N
  have S : List.range q ⊆ keep q f i := by
    intro t H
    have T := List.mem_range.mp H
    have B : f (i*q+t)<p := Nat.lt_of_not_ge (fun D => N ⟨t,T,D⟩)
    exact member.mpr ⟨T,(paid W B (E _ B) I T rfl).symm⟩
  have := List.nodup_range.length_le_of_subset S
  rw [List.length_range,E _ I] at this
  omega

def outsider (p q : Nat) (f : Word) (i : Nat) :=
  ((List.range q).find? (fun t => decide (p≤f (i*q+t)))).getD 0

theorem outside (C : ∃ t,t<q ∧ p≤f (i*q+t)) :
    outsider p q f i<q ∧ p≤f (i*q+outsider p q f i) := by
  obtain ⟨t,T,A⟩ := C
  unfold outsider
  cases E : (List.range q).find? (fun u => decide (p≤f (i*q+u))) with
  | some u =>
    have V := List.find?_some E
    simp only [decide_eq_true_eq] at V
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some E),V⟩
  | none =>
    have D := List.find?_eq_none.mp E _ (List.mem_range.mpr T)
    simp [A] at D

theorem spares (W : works (p*q) q s r f g) (L : r<q) (K : cost p q f≤p*(q-r)) :
    p+(p+1)/2≤s := by
  let a (i) := 2*i*q+outsider p q f (2*i)
  have C (i) (I : i<(p+1)/2) := outside (changed W L K (i:=2*i) (by omega))
  have E (i) (I : i<(p+1)/2) : a i<p*q ∧ p≤f (a i) ∧ f (a i)<s := by
    have U : a i<p*q := inside (show 2*i<p by omega) (C i I).1
    exact ⟨U,(C i I).2,W.1 _ U⟩
  have S (i j) (I : i<(p+1)/2) (D : i<j) : a i+q≤a j := by
    have B := step (show 2*i+1<2*j by omega) q
    rw [Nat.succ_mul] at B
    have T := (C i I).1
    unfold a
    omega
  have A := (early_iff _ _ _).mp W.2.2.1
  have U : (p+1)/2≤s-p := by
    apply fit (f:=fun i => f (a i)-p)
    · intro i I
      have T := E i I
      dsimp only;omega
    intro i j I J R
    obtain ⟨X,M,_⟩ := E i I
    obtain ⟨Y,B,_⟩ := E j J
    have N : f (a i)=f (a j) := by omega
    rcases Nat.lt_trichotomy i j with O|O|O
    · have := S i j I O
      have := A _ _ X Y (by omega) N
      omega
    · exact O
    · have := S j i J O
      have := A _ _ Y X (by omega) N.symm
      omega
  omega

end Slips

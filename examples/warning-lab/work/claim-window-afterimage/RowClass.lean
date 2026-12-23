import LiveRate
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {p : Plan} {Q T : R[X]} {k a d h t e i x y b j : ℕ}

structure Live (k a d h : ℕ) : Prop where
  room : d≤k.log2+h
  starts : 2^h∣ways a k
  rate : ∀ ⦃x y : ℕ⦄, x≡a [MOD 2^d] → y≡a [MOD 2^d] → ∀ j,
    ways x k≡ways y k [MOD 2^(h+j)] ↔ x≡y [MOD 2^(d+j)]

def Paid (p : Plan) (i d h e t : ℕ) :=
  i∈p.S ∧ radius p.S i≤d ∧ Quiet p.u p.v p.m i d e t ∧
  d≤p.k.log2+h ∧ h+p.w=rent p.S i+e+d ∧
  rent p.S i+e<p.E ∧ h+p.w≤p.E

instance (p : Plan) (i d h e t : ℕ) : Decidable (Paid p i d h e t) := by
  unfold Paid;infer_instance

theorem belongs (law : Fits p Q T) (ok : Paid p i d h e t) : Live p.k i d h := by
  obtain ⟨hi,wide,zone,room,bill,cost,low⟩ := ok
  refine ⟨room,?_,?_⟩
  · have p0 : (2:R)^p.E∣(reports p.k).eval (i:R) := by
      simpa only [vanishes hi,zero_mul,sub_zero] using fit_eval law i
    rw [←cast_dvd,←factorial_cancel law.fact,←Nat.cast_mul,←reports_at]
    exact dvd_trans (pow_dvd_pow _ low) p0
  · intro x y X Y j
    exact live_rate law hi zone wide X Y cost (by omega)

theorem Live.neighbors (L : Live k a d h) (X : x≡a [MOD 2^d]) :
    2^h∣ways x k := by
  have e := (L.rate X (Nat.ModEq.refl _) 0).mpr X
  exact Nat.modEq_zero_iff_dvd.mp (e.trans (Nat.modEq_zero_iff_dvd.mpr L.starts))

theorem Live.choice (L : Live k a d h) (X : x≡a [MOD 2^d])
    (ok : ways x k≡y [MOD 2^(h+j)]) :
    ways (x+2^(d+j)) k≡y [MOD 2^(h+(j+1))] ↔ ¬ways x k≡y [MOD 2^(h+(j+1))] := by
  have edges := first_new x (d+j)
  have upper := (edges.1.symm.of_dvd (Nat.pow_dvd_pow _ (Nat.le_add_right _ _))).trans X
  have same := (L.rate upper X j).mpr edges.1.symm
  have no : ¬ ways (x+2^(d+j)) k≡ways x k [MOD 2^(h+(j+1))] := by
    rw [L.rate upper X (j+1),←add_assoc]
    exact fun e => edges.2 e.symm
  rw [←cast_same] at same ok
  rw [←add_assoc,←cast_same] at no
  rw [←add_assoc,←cast_same,←cast_same]
  exact digit_choice ok (by rwa [sub_sub_sub_cancel_right]) (by rwa [sub_sub_sub_cancel_right])

def follow (k a d h y : ℕ) : ℕ → ℕ
  | 0 => a%2^d
  | j+1 =>
    let n := follow k a d h y j
    if (along n k).2≡y [MOD 2^(h+(j+1))] then n else n+2^(d+j)

theorem Live.follow_ok (L : Live k a d h) (low : 2^h∣y) (j : ℕ) :
    let n := follow k a d h y j
    n≡a [MOD 2^d] ∧ ways n k≡y [MOD 2^(h+j)] ∧ n<2^(d+j) := by
  induction j with
  | zero =>
    dsimp only
    rw [follow,add_zero,add_zero]
    have m : a%2^d≡a [MOD 2^d] := Nat.mod_mod _ _
    exact ⟨m,(Nat.modEq_zero_iff_dvd.mpr (L.neighbors m)).trans
      (Nat.modEq_zero_iff_dvd.mpr low).symm,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  | succ j ih =>
    dsimp only at *
    obtain ⟨u,v,c⟩ := ih
    rw [follow,←add_assoc d,pow_succ (2:ℕ) (d+j)]
    dsimp only
    split
    · next ok => rw [along_exact] at ok;exact ⟨u,ok,by omega⟩
    · next bad =>
      rw [along_exact] at bad
      have m := ((first_new (follow k a d h y j) (d+j)).1.symm.of_dvd
        (Nat.pow_dvd_pow _ (Nat.le_add_right _ _))).trans u
      exact ⟨m,(L.choice u v).mpr bad,by omega⟩

theorem Live.unique (L : Live k a d h) (low : 2^h∣y) (j n : ℕ) :
    (n≡a [MOD 2^d] ∧ ways n k≡y [MOD 2^(h+j)]) ↔
      n≡follow k a d h y j [MOD 2^(d+j)] := by
  obtain ⟨m,v,_⟩ := L.follow_ok low j
  constructor
  · rintro ⟨e,q⟩
    exact (L.rate e m j).mp (q.trans v.symm)
  · intro same
    have e := (same.of_dvd (Nat.pow_dvd_pow _ (Nat.le_add_right _ _))).trans m
    exact ⟨e,((L.rate e m j).mpr same).trans v⟩

end Window.Spill

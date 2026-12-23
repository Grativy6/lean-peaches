import Ending
namespace Window.Rung
open Window.K Window.Warning Window.Census Window.Samples Finset
open Window.Cover (End Slice First atlas)

def marks (k B b y : ℕ) := (seeds k B).map (label k b y)

theorem all_endings {k B c b y : ℕ} (hk : 0<k) (ok : forest k B 0 = some c)
    (le : B≤b) (low : 2^B ∣ y) (n : ℕ) :
    Slice k b y n ↔ ∃ a ∈ marks k B b y, Window.Cover.Fits a n := by
  obtain ⟨ready,_,cover⟩ := complete hk ok
  constructor
  · intro match'
    have div := ((show y ≡ ways n k [MOD 2^b] from match').dvd_iff
      (Nat.pow_dvd_pow _ le)).mp low
    obtain ⟨s,mem,f⟩ := cover n div
    obtain ⟨live,lo⟩ := ready _ mem
    exact ⟨_,List.mem_map.mpr ⟨s,mem,rfl⟩,(label_iff hk live (lo.trans le)
      (dvd_trans (Nat.pow_dvd_pow 2 lo) low)).mpr ⟨f,match'⟩⟩
  · rintro ⟨a,ha,f⟩
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp ha
    obtain ⟨live,lo⟩ := ready _ mem
    exact ((label_iff hk live (lo.trans le) (dvd_trans (Nat.pow_dvd_pow 2 lo) low)).mp f).2

theorem agrees {k B c b y : ℕ} (hk : 0<k) (ok : forest k B 0 = some c)
    (lt : B<b) (low : 2^B ∣ y) :
    (marks k B b y).toFinset = atlas k b y := by
  have good {a : End} (h : a ∈ marks k B b y) : a ∈ atlas k b y := by
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨live,lo⟩ := (complete hk ok).1 _ mem
    exact Window.Cover.mem_book.mpr ⟨by
      have := live.floor
      unfold label
      dsimp
      omega,indispensable hk live (by omega) (dvd_trans (Nat.pow_dvd_pow 2 lo) low)⟩
  ext a
  rw [List.mem_toFinset]
  refine ⟨good,fun h => ?_⟩
  have first := (Window.Cover.mem_book.mp h).2
  obtain ⟨d,hd,match'⟩ := (all_endings hk ok lt.le low _).mp first.holds
  have e := Window.Cover.first_unique first (Window.Cover.mem_book.mp (good hd)).2
    (show Window.Cover.Fits a a.2 from Nat.mod_eq_of_lt first.1) match'
  rwa [e]

theorem weights {k B c b y : ℕ} (hk : 0<k) (ok : forest k B 0 = some c)
    (le : B≤b) :
    ((marks k B b y).map (fun a => 2^(k.log2+b-a.1))).sum = c := by
  obtain ⟨ready,price,_⟩ := complete hk ok
  rw [marks,List.map_map,←price,load]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have h := ready s hs
  have l := h.1.floor
  have e := h.2
  simp only [Function.comp_apply,label,weight]
  congr 1
  omega

theorem sum_positive {α : Type} [DecidableEq α] (f : α → ℕ) (pos : ∀ x, 0<f x)
    (xs : List α) :
    (∑ a ∈ xs.toFinset, f a) ≤ (xs.map f).sum ∧
      ((∑ a ∈ xs.toFinset, f a) = (xs.map f).sum → xs.Nodup) := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      have p := pos a
      exact ⟨by omega,fun _ => by omega⟩
    · rw [sum_insert h]
      exact ⟨Nat.add_le_add_left ih.1 _,fun e =>
        List.nodup_cons.mpr ⟨fun m => h (List.mem_toFinset.mpr m),ih.2 (Nat.add_left_cancel e)⟩⟩

theorem distinct {k B c b y : ℕ} (hk : 0<k) (ok : forest k B 0 = some c)
    (lt : B<b) (low : 2^B ∣ y) : (marks k B b y).Nodup := by
  apply (sum_positive (fun a : End => 2^(k.log2+b-a.1)) (fun _ => Nat.two_pow_pos _) _).2
  rw [weights hk ok lt.le,agrees hk ok lt low]
  have amt := whole ok b y lt.le (Nat.modEq_zero_iff_dvd.mpr low).symm
  rw [Window.Cover.area _ _ _ hk] at amt
  exact amt

theorem number {k B c b y : ℕ} (hk : 0<k) (ok : forest k B 0 = some c)
    (lt : B<b) (low : 2^B ∣ y) :
    (atlas k b y).card = (seeds k B).length := by
  rw [←agrees hk ok lt low,List.toFinset_card_of_nodup (distinct hk ok lt low),marks,List.length_map]

theorem at_most_k {k B c : ℕ} (hk : 0<k) (ok : forest k B 0 = some c) :
    (seeds k B).length ≤ k := by
  rw [←number hk ok (Nat.lt_succ_self _) (dvd_zero _)]
  exact Window.Cover.atlas_bound k _ _ hk

end Window.Rung

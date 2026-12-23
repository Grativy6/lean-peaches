import NearMiss
noncomputable section
namespace Window.Shorter
open Window.Roots Window.Settling Window.Warning Window.K Window.Derivative Window.Missing Finset

variable {k x y a b L : ℕ} {z : D}

theorem trim (p : a≤b) (e : x%2^b=addr b z) :
    x%2^a=addr a z := by
  rw [←Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow _ p),e,prefix_low _ p]

theorem unique_ordered (hk : 16≤k) (rx : rare k x) (ry : rare k y) (lt : x<y)
    (same : x%2^(first k)=y%2^(first k)) : False := by
  obtain ⟨r,rmem,i,lo,u,xr⟩ := shows hk rx
  obtain ⟨s,smem,j,hi,v,ys⟩ := shows hk ry
  have eq := (trim u xr).symm.trans (same.trans (trim v ys))
  have inj := card_image_iff.mp ((distinct_iff k (first k)).mpr le_rfl)
  have id : r=s := inj rmem smem eq
  subst s
  have h : x.log2≤y.log2 := by
    have ex : x≠0 := by
      intro ez
      have p := rx.1
      rw [ez] at p
      change start k≤0 at p
      unfold start at p
      omega
    exact (Nat.le_log2 (by omega : y≠0)).mpr ((Nat.log2_self_le ex).trans lt.le)
  apply excludes hk ry lt rx.1 (a:=min i j)
  · have a := Nat.mul_le_mul_left k h
    omega
  · exact (trim (min_le_left _ _) xr).trans (trim (min_le_right _ _) ys).symm

theorem one_per_root (hk : 16≤k) (rx : rare k x) (ry : rare k y)
    (same : x%2^(first k)=y%2^(first k)) : x=y := by
  rcases lt_trichotomy x y with lt|e|lt
  · exact (unique_ordered hk rx ry lt same).elim
  · exact e
  · exact (unique_ordered hk ry rx lt same.symm).elim

theorem record_rare (hk : 16≤k) (rx : rare k x) :
    x%2^(first k)∈locations k (first k) := by
  obtain ⟨r,m,_,_,u,eq⟩ := shows hk rx
  exact mem_image.mpr ⟨r,m,(trim u eq).symm⟩

theorem bounded (hk : 16≤k) (s : Finset ℕ) (tested : ∀ n∈s, rare k n) :
    s.card≤(places k).card := by
  have h := (distinct_iff k (first k)).mpr le_rfl
  rw [←h]
  exact card_le_card_of_injOn (fun x => x%2^(first k))
    (fun x m => record_rare hk (tested x m))
    (fun x mx y my e => one_per_root hk (tested x mx) (tested y my) e)

theorem rare_size (hk : 16≤k) :
    {n | rare k n}.Finite ∧ {n | rare k n}.ncard ≤ (places k).card := by
  have finite : {n | rare k n}.Finite := by
    by_contra h
    obtain ⟨s,a,b⟩ := Set.Infinite.exists_subset_card_eq h ((places k).card+1)
    have e := bounded hk s fun _ m => a m
    omega
  refine ⟨finite,?_⟩
  rw [Set.ncard_eq_toFinset_card _ finite]
  exact bounded hk _ fun _ m => finite.mem_toFinset.mp m

theorem hit_address (hk : 16≤k) (hx : Extra x k) (hy : Extra y k)
    (lx : start k≤x.log2) (ly : start k≤y.log2) (le : first k≤L)
    (same : x%2^L=y%2^L) : x=y := by
  have eq := congrArg (·%2^first k) same
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le),Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)] at eq
  exact one_per_root hk (hit_is_rare hk lx hx) (hit_is_rare hk ly hy) eq

theorem hits (hk : 16≤k) (s : Finset ℕ) (h : ∀ n∈s, start k≤n.log2 ∧ Extra n k) :
    s.card≤(places k).card :=
  bounded hk s fun n mem => hit_is_rare hk (h n mem).1 (h n mem).2

theorem clean_size (hk : 16≤k) (s : Finset ℕ)
    (h : ∀ n∈s, 48*k*(k.log2+3)≤n.log2 ∧ Extra n k) :
    s.card≤(places k).card := by
  apply hits hk
  intro n m
  have t := (scale_range hk).2
  unfold Window.Slots.samples at t
  exact ⟨t.trans (by rw [show 48*((k.log2+3)*k)=48*k*(k.log2+3) by ring];exact (h n m).1),
    (h n m).2⟩

end Window.Shorter

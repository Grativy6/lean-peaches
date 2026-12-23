import KeepReading
namespace Window.Address
open Window.K Window.Warning Window.Samples

def Decides (m t d L B N : ℕ) :=
  ∀ n r, N≤n → N≤r → 2^d ∣ ways n (2*m) → 2^d ∣ ways r (2*m) →
    seen m t L n=seen m t L r → n%2^B=r%2^B

-- Every input scale s or higher can actually realize the worst slope.
def ExistsFrom (k q s e : ℕ) := ∀ j≥s, ∃ r, Regular k q j e r

variable {m k q s e t L d N a x y : ℕ}

theorem attainable (hi : k<2*2^q) (room : e≤s+1)
    (one : Regular k q s e x) (two : Regular k q (s+1) e y) : ExistsFrom k q s e := by
  intro j le
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · exact eq ▸ ⟨x,one⟩
  obtain ⟨r,_,h⟩ := keep_going hi room two (j-(s+1))
  rw [Nat.add_sub_of_le lt] at h
  exact ⟨r,h⟩

theorem next_address (q j r : ℕ) :
    r%2^(q+j+1)≠(r+stride q j)%2^(q+j+1) := by
  intro eq
  have v := (Nat.modEq_iff_dvd' (Nat.le_add_right r (stride q j))).mp eq
  rw [Nat.add_sub_cancel_left] at v
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp v
  omega

theorem equal_outputs (hi : k<2*2^q) {j r : ℕ} (reg : Regular k q j e r) (le : d≤j+e)
    (N : ℕ) :
    ∃ n u, N≤n ∧ N≤u ∧ 2^d ∣ ways n k ∧ 2^d ∣ ways u k ∧
      n%2^(q+j)=u%2^(q+j) ∧ n%2^(q+j+1)≠u%2^(q+j+1) := by
  have p := Nat.pow_dvd_pow 2 le
  have v : 2^(j+e) ∣ Window.Samples.slope k r (stride q j) :=
    (reg.2.dvd_iff (Nat.pow_dvd_pow _ (by omega : j+e≤j+e+1))).mpr (dvd_refl _)
  have w := dvd_add reg.1 v
  rw [Window.Samples.slope,Nat.add_sub_of_le (ways_mono_runs _ _ _ (by omega))] at w
  obtain ⟨n,nl,nx,nc⟩ := arbitrarily_large (l:=q+j+1) hi (dvd_trans p reg.1) N
  obtain ⟨u,ul,ux,uc⟩ := arbitrarily_large (l:=q+j+1) hi (dvd_trans p w) N
  refine ⟨n,u,nl,ul,nc,uc,?_,by rw [nx,ux];exact next_address _ _ _⟩
  rw [clip nx (Nat.le_succ _),clip ux (Nat.le_succ _)]
  simp [stride]

def depth (a L q d e : ℕ) := max (a+L) (q+(d-e))

theorem decide_depth {B : ℕ} (law : Resolves m a t)
    (hi : 2*m<2*2^q) (room : e≤s+1) (start : q+s≤a+L)
    (good : From (2*m) q s e) (real : ExistsFrom (2*m) q s e)
    (known : Clear m a t d L N) :
    Decides m t d L B N ↔ B≤depth a L q d e := by
  let b := depth a L q d e
  constructor
  · intro enough
    by_contra! long
    let j := b-q
    have low : s≤j := by unfold j b depth;omega
    have fit : d≤j+e := by unfold j b depth;omega
    obtain ⟨r,p⟩ := real j low
    obtain ⟨n,u,nl,ul,nh,uh,z,diff⟩ := equal_outputs hi p fit N
    have l : a+L≤q+j := by unfold j b depth;omega
    have eq := digit_address law (clip z l)
    have sum : q+j=b := by unfold j b depth;omega
    exact diff (clip (enough n u nl ul nh uh eq) (by rw [sum];exact long))
  · intro le n u nl ul nh uh same
    have eq := known n u nl ul nh uh same
    have high := extend hi room good nh uh (clip eq start)
    unfold depth at le
    by_cases y : B≤a+L
    · exact clip eq y
    exact clip high (by omega)

end Window.Address

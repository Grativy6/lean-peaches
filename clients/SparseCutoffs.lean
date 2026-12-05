import clients.MertensEnvelope
import clients.GridCover

/-! A sparse, row-based nomination; denominator obstruction and the unpaid tail. -/
namespace CleanPeaches.SparseCutoffs
open Finset ResidueRow MovingPair PaidWindow
open scoped ArithmeticFunction.Moebius

def signal (H : ℕ) : ℚ := |1-(dyadic H).value (2*H+1)|

/-- One checkpoint from the two rows before the rest of their bills are consulted. -/
theorem first_reading (H : ℕ) :
    2*(1-(dyadic H).value (2*H+1)) =
      2*MertensEnvelope.mertens (2*H+1) + MertensEnvelope.drift H + MertensEnvelope.drift (2*H) := by
  let k := 2*H+1
  have hk : 0 < k := by dsimp [k]; omega
  have short : k/(H+1) = 1 := Nat.div_eq_of_lt_le (by dsimp [k]; omega) (by dsimp [k]; omega)
  have long : k/(2*H+1) = 1 := Nat.div_self hk
  have a := MertensEnvelope.lap_reading H k hk
  have b := MertensEnvelope.lap_reading (2*H) k hk
  simp only [short,long,Nat.Ioc_succ_singleton,sum_singleton,Nat.zero_add,Nat.div_one] at a b
  change 2*(1-(dyadic H).value k) = 2*MertensEnvelope.mertens k+_+_
  rw [dyadic,midpoint_reading]
  unfold TailCancellation.err at a b
  linarith only [a,b]

def eligible (j : ℕ) : Finset ℕ := (Icc (4^j) (2*4^j)).filter (fun H ↦ (2*H-1).Prime)

theorem available (j : ℕ) : (eligible j).Nonempty := by
  let B := 4^j
  have pos : 0 < B := by dsimp [B]; positivity
  obtain ⟨p,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*B) (by omega)
  obtain ⟨q,eq⟩ := prime.odd_of_ne_two (by omega)
  refine ⟨q+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩⟩
  · change B ≤ q+1; omega
  · change q+1 ≤ 2*B; omega
  · rwa [show 2*(q+1)-1 = p by omega]

def best (j : ℕ) : ℚ := ((eligible j).image signal).min' ((available j).image _)
private def tied (j : ℕ) := (eligible j).filter (fun h ↦ signal h = best j)
private theorem tied_nonempty (j : ℕ) : (tied j).Nonempty := by
  have present : best j ∈ (eligible j).image signal := min'_mem _ _
  obtain ⟨h,mem,eq⟩ := mem_image.mp present
  exact ⟨h,mem_filter.mpr ⟨mem,eq⟩⟩

/-- Ties go to the least cutoff. None of the candidate prices are used here. -/
def pick (j : ℕ) := (tied j).min' (tied_nonempty j)

theorem pick_spec (j : ℕ) :
    pick j ∈ eligible j ∧ (∀ H ∈ eligible j, signal (pick j) ≤ signal H) ∧
      (∀ H ∈ eligible j, signal H = signal (pick j) → pick j ≤ H) := by
  have winner : pick j ∈ tied j := min'_mem _ _
  obtain ⟨yes,eq⟩ := mem_filter.mp winner
  refine ⟨yes,fun h hh ↦ ?_,fun h hh same ↦ ?_⟩
  · rw [eq]; exact min'_le _ _ (mem_image_of_mem _ hh)
  · exact min'_le _ _ (mem_filter.mpr ⟨hh,same.trans eq⟩)

theorem separated (j : ℕ) : 2*pick j ≤ pick (j+1) := by
  have upper := (mem_Icc.mp (mem_filter.mp (pick_spec j).1).1).2
  have lower := (mem_Icc.mp (mem_filter.mp (pick_spec (j+1)).1).1).1
  rw [pow_succ] at lower
  omega

theorem index_le (j : ℕ) : j ≤ pick j := by
  have bound := (mem_Icc.mp (mem_filter.mp (pick_spec j).1).1).1
  exact (Nat.lt_pow_self (a:=4) (n:=j) (by decide)).le.trans bound

/-- An unbounded supply of successes is exactly what makes arbitrarily large
skips possible. The general extracted sequence can differ from the chosen nominees. -/
def Pays (H : ℕ) : Prop := ((dyadic H).bill H)^2 ≤ (H:ℚ)+1

theorem can_skip_iff : (∀ K : ℕ, ∃ H ≥ K, Pays H) ↔
    ∃ g : ℕ → ℕ, (∀ j, 2*g j+1 ≤ g (j+1)) ∧ ∀ j, Pays (g j) := by
  constructor
  · intro often
    choose next large paid using often
    let g : ℕ → ℕ := Nat.rec (next 1) (fun _ prev ↦ next (2*prev+1))
    refine ⟨g,fun j ↦ large _,fun j ↦ ?_⟩
    cases j with
    | zero => exact paid 1
    | succ j => exact paid _
  · rintro ⟨g,skips,paid⟩ K
    refine ⟨g K,?_,paid K⟩
    induction K with
    | zero => omega
    | succ j ih => have := skips j; omega

theorem nonvanishing_of_often_selected (often : ∀ j : ℕ, ∃ i ≥ j, Pays (pick i))
    {s : ℂ} (right : 3/4 < s.re) (offPole : s ≠ 1) : riemannZeta s ≠ 0 := by
  apply nonvanishing_of_late_square _ right offPole
  intro K
  obtain ⟨j,late,paid⟩ := often K
  exact ⟨pick j,late.trans (index_le j),paid⟩

/-- A prime in the longer half separates the two rows arithmetically. Before
its completed-lap count is divisible by p, the doubled residual has denominator
divisible by p, regardless of the observed real size. -/
theorem isolated_lap {p H k : ℕ} [Fact p.Prime]
    (short : H < p) (long : p ≤ 2*H) (active : ¬p ∣ k/(2*H+1)) :
    padicNorm p (2*(1-(dyadic H).value k)) = p := by
  let floors := ∑ d ∈ Icc 1 (2*H), (μ d : ℚ)*((k/d:ℕ):ℚ)
  let z := (1-(base H).value k)+(1-floors)
  let anchor := ((2*H+1:ℕ):ℚ)*FirstPower.moebiusSlope (2*H)*((k/(2*H+1):ℕ):ℚ)
  have parts : 2*(1-(dyadic H).value k) = z+anchor := by
    rw [dyadic,midpoint_reading,floor_reading (2*H) k]
    dsimp [z,floors,anchor]; ring
  have integral : padicNorm p floors ≤ 1 := by
    apply padicNorm.sum_le' _ zero_le_one
    intro d _
    rw [padicNorm.mul]
    exact (mul_le_mul (padicNorm.of_int _) (padicNorm.of_nat _) (padicNorm.nonneg _) zero_le_one).trans_eq (one_mul 1)
  have left : padicNorm p z ≤ 1 := padicNorm.nonarchimedean.trans
    (max_le (padicNorm.sub.trans (max_le padicNorm.one.le (PrimeTurn.base_integral short k)))
      (padicNorm.sub.trans (max_le padicNorm.one.le integral)))
  have nd := IsolatedPrime.not_dvd_below_twice (p:=p) (j:=2*H+1) (by omega) (by omega) (by omega)
  have right : padicNorm p anchor = p := by
    dsimp only [anchor]
    rw [padicNorm.mul,padicNorm.mul,(padicNorm.nat_eq_one_iff _).2 nd,
      PrimeTurn.norm_slope long (by omega), (padicNorm.nat_eq_one_iff _).2 active,one_mul,mul_one]
  have hp : 1 < (p:ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [parts,padicNorm.add_eq_max_of_ne (by linarith only [left,right,hp]),right,
    max_eq_right (left.trans hp.le)]

theorem first_ne_one {H : ℕ} (pos : 0 < H) : (dyadic H).value (2*H+1) ≠ 1 := by
  obtain ⟨p,pp,above,below⟩ := Nat.exists_prime_lt_and_le_two_mul H pos.ne'
  let : Fact p.Prime := ⟨pp⟩
  have hp := isolated_lap (p:=p) (k:=2*H+1) above below (by
    simpa only [Nat.div_self (Nat.succ_pos _)] using pp.not_dvd_one)
  intro eq
  rw [eq,sub_self,mul_zero,padicNorm.zero] at hp
  exact pp.ne_zero (by exact_mod_cast hp.symm)

private theorem midpoint_mass (r s : ResidueRow) :
    2*(midpoint r s).amplitude ≤ r.amplitude+s.amplitude := by
  let U := r.support ∪ s.support
  have total (v : ResidueRow) (hv : v.support ⊆ U) :
      ∑ d ∈ U, |v.coeff d| = v.amplitude-1 := by
    rw [←sum_subset hv (fun d _ out ↦ by simp [coeff,out])]
    unfold amplitude
    rw [add_sub_cancel_left,←sum_coe_sort]
    apply sum_congr rfl
    intro d _
    simp [coeff,d.property]
  have shape : (midpoint r s).amplitude =
      1+∑ d ∈ U, |(r.coeff d+s.coeff d)/2| := by
    change 1+(∑ d : ↥U, |(r.coeff d.val+1*s.coeff d.val)/2|) = _
    simp only [one_mul]
    rw [sum_coe_sort U (fun d : ℕ ↦ |(r.coeff d+s.coeff d)/2|)]
  have bound := sum_le_sum (s:=U) (fun d _ ↦ abs_add_le (r.coeff d) (s.coeff d))
  rw [sum_add_distrib,total r subset_union_left,total s subset_union_right] at bound
  rw [shape]
  simp_rw [abs_div, abs_of_pos (by decide : (0:ℚ)<2)]
  rw [←sum_div]
  linarith only [bound]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem small_windows : ∀ h : Fin 64, 2 ≤ h.val → (2*h.val-1).Prime →
    (dyadic h.val).window h.val < (2*h.val-1)*(2*h.val+1) := by decide +kernel

theorem tagged_window {H : ℕ} (prime : (2*H-1).Prime) :
    (dyadic H).window H < (2*H-1)*(2*H+1) := by
  have two := prime.two_le
  by_cases lo : 64 ≤ H
  · have baseline (n : ℕ) (hn : 64 ≤ n) : (base n).amplitude ≤ (n:ℚ)+3 := by
      have a := PrimeTurn.amplitude_le_weights (show 0<n by omega)
      have b := TurnGrid.weight_budget_from_64 hn
      linarith only [a,b]
    have total := midpoint_mass (base H) (base (2*H))
    have twice := baseline (2*H) (by omega)
    push_cast at twice
    have high : (dyadic H).amplitude ≤ (2*H-1:ℕ) := by
      rw [Nat.cast_sub (by omega)]; push_cast
      change 2*(dyadic H).amplitude ≤ _ at total
      have hh : (64:ℚ) ≤ H := by exact_mod_cast lo
      linarith only [total,twice,baseline H lo,hh]
    have pos : 0 ≤ (dyadic H).amplitude := by unfold amplitude; positivity
    have sq := pow_le_pow_left₀ pos high 2
    have w : (dyadic H).window H ≤ (2*H-1)^2 := by
      apply max_le _ (Nat.ceil_le.mpr (by exact_mod_cast sq))
      have n : H ≤ 2*H-1 := by omega
      exact n.trans (Nat.le_self_pow (n:=2) (by decide) _)
    exact w.trans_lt (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  · have atLeast : 2 ≤ H := by omega
    exact small_windows ⟨H,by omega⟩ atLeast prime

/-- For every nominee, even at arbitrarily late shells, every billed address
past the two fitted prefixes incurs a strictly positive charge. -/
theorem no_exact_shared_cell (j k : ℕ) (after : 2*pick j < k)
    (billed : k ≤ (dyadic (pick j)).window (pick j)) : (dyadic (pick j)).value k ≠ 1 := by
  let H := pick j
  let p := 2*H-1
  have pp : p.Prime := (mem_filter.mp (pick_spec j).1).2
  let : Fact p.Prime := ⟨pp⟩
  have two := pp.two_le
  have above : H < p := by dsimp only [p] at *; omega
  have high := billed.trans_lt (tagged_window pp)
  have qpos : 0 < k/(2*H+1) := Nat.div_pos (by exact after) (Nat.succ_pos _)
  have qsmall : k/(2*H+1) < p := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr high
  have norm := isolated_lap (p:=p) (k:=k) above (by dsimp [p]; omega)
    (fun divides ↦ (Nat.not_le_of_gt qsmall) (Nat.le_of_dvd qpos divides))
  intro eq
  change (dyadic H).value k = 1 at eq
  rw [eq,sub_self,mul_zero,padicNorm.zero] at norm
  exact pp.ne_zero (by exact_mod_cast norm.symm)

/-- Translate the entire shared tail by a single reading, leaving the earlier
charges intact. The signed first moment measures the cost of translating back. -/
def tailWeight (H i : ℕ) : ℚ := if 2*H < i+1 then 1 else 0
def firstError (H : ℕ) : ℚ := 1-(dyadic H).value (2*H+1)
def centered (H i : ℕ) : ℚ := 1-(dyadic H).value (i+1)-firstError H*tailWeight H i
def centeredBill (H W : ℕ) : ℚ := ∑ i ∈ range W, (centered H i)^2*TailCancellation.weight i
def moment (H W : ℕ) : ℚ := ∑ i ∈ range W, tailWeight H i*centered H i*TailCancellation.weight i
def tailMass (H W : ℕ) : ℚ := ∑ i ∈ range W, (tailWeight H i)^2*TailCancellation.weight i

theorem full_price (H : ℕ) :
    let W := (dyadic H).window H
    (dyadic H).bill H = centeredBill H W + 2*firstError H*moment H W +
      (firstError H)^2*tailMass H W := by
  dsimp only
  unfold bill centeredBill moment tailMass
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold centered cellCharge TailCancellation.weight
  ring

/-- A row vanishing arbitrarily close to the first target still has to pay its
centered bill. This sufficient test keeps the remaining term explicit. -/
theorem square_of_centered {H : ℕ} {t : ℚ}
    (allowed : t^2 ≤ (H:ℚ)+1)
    (room : let W := (dyadic H).window H
      centeredBill H W + 2 * |firstError H| * |moment H W| + (firstError H)^2*tailMass H W ≤ t) :
    Pays H := by
  have cross := le_abs_self (firstError H*moment H ((dyadic H).window H))
  rw [abs_mul] at cross
  dsimp only at room
  have h := full_price H
  dsimp only at h
  have bound : (dyadic H).bill H ≤ t := by linarith only [h,cross,room]
  exact (pow_le_pow_left₀ (bill_nonneg ..) bound 2).trans allowed

end CleanPeaches.SparseCutoffs

import FixedLabels

noncomputable section
namespace Stripes.Fixed
open Center Slide Seven SquareTest Expansion Finset
open Window.K (ways)

variable {m t a i j u b s w d : ℕ}

/-- A label consists of the start, the sample and the local block number.
    The multiplier, ordinary address, split depth and offset may all change. -/
def AtSample (b i m : ℕ) : Prop :=
  ∃ t a j u d : ℕ, t ≤ 2^(m-1) ∧ Trace m 2 b t a i j u ∧
    4 ≤ d ∧ Frequency.Seed (row b m t) a d

theorem packet_price (late : 28 ≤ m) (side : b ≤ 1) (fit : t ≤ 2^(m-1))
    (tr : Trace m 2 b t a i j u) (index : 4 ≤ i) (_high : i ≤ m) (old : 4 ≤ d)
    (seed : Frequency.Seed (row b m t) a d)
    (off : a-i=2^i*2^(m-i)*s)
    (eqN : 2^m*t=ways i b*2^(m-i)*s+liftBlock i w*(2^(m-i))^2) :
    (↑(2^(m-i):ℕ):ℤ)^4 ∣ (packet b i (ways i b) (liftBlock i w)).val (2^(m-i)) s := by
  have above := tr.inside.trans_lt tr.away
  have gap := tr.gap
  rw [← Nat.cast_sub above.le] at gap
  have low : 2^m ∣ a-i := by exact_mod_cast gap
  have aboveLog := (Nat.le_log2 (by omega : i≠0)).mpr (by omega : 2^2 ≤ i)
  have depth := (tr.distance (by omega : 2 ≤ i.log2)
    (Nat.log2_self_le (by omega)) Nat.lt_log2_self).1
  have deep : High (↑(a-i:ℕ):ℚ) ((m:ℤ)+4) := by
    have sz := Nat.pow_le_pow_right (by decide : 0<2)
      ((Nat.le_log2 (by omega : i≠0)).mpr (by omega : 2^2 ≤ i))
    rw [Nat.cast_sub above.le]
    exact depth.of_le (by omega)
  have cap : 2^m*t+b ≤ 2^(2*m) := by
    have lim := Nat.mul_le_mul_left (2^m) fit
    rw [← pow_add,show m+(m-1)=2*m-1 by omega] at lim
    have pow := Nat.two_pow_pos (2*m-1)
    have eq : 2^(2*m)=2^(2*m-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  have known : Frequency.Seed (2^m*t+b) (i+(a-i)) d := by
    rw [Nat.add_sub_of_le above.le,add_comm _ b]
    exact seed
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    packet_dvd late side (by omega : 2 ≤ i) (dvd_mul_right _ _) deep
      (Nat.le_of_dvd (by omega) low) cap old known (rfl : 2^(m-i)=2^(m-i)) eqN off

theorem fixed_block (side : b ≤ 1) (index : 4 ≤ i) (pos : 0 < w) :
    ∃ T : ℕ, ∀ m ≥ T, ∀ t a j u d, t ≤ 2^(m-1) →
      Trace m 2 b t a i j u → 4 ≤ d → Frequency.Seed (row b m t) a d →
      t≠2^(m-i.log2)*w+u := by
  let W := liftBlock i w
  let p := packet b i (ways i b) W
  have live : 0 < W := Nat.mul_pos (Nat.two_pow_pos _) pos
  obtain ⟨zero,one,first⟩ := shape_start side index live
  obtain ⟨T,all⟩ := bounded_packet (by omega : b < i) (ways_size side index).le
    live zero one first
  refine ⟨T+i+p.a.natAbs,?_⟩
  intro m late t a j u d fit tr old seed form
  have high : i ≤ m := by omega
  obtain ⟨x,off,eqN,le⟩ := decompose tr high index form
  have paid := packet_price tr.late side fit tr index high old seed off eqN
  obtain ⟨q,eqz,eqy⟩ := give_source tr.late side fit tr high old seed off eqN
  have big : p.a.natAbs < 2^(m-i) := (show p.a.natAbs ≤ m-i by omega).trans_lt Nat.lt_two_pow_self
  apply all m (by omega) q x (↑(2^(m-i):ℕ)) (by omega)
    (by exact_mod_cast big) (by exact_mod_cast le)
  · exact_mod_cast eqz
  · exact_mod_cast eqy
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using paid

theorem fixed_sample (side : b ≤ 1) (index : 4 ≤ i) :
    ∃ T : ℕ, ∀ m ≥ T, ¬AtSample b i m := by
  let blocks := Ico 1 (2^(i.log2-2+1))
  have each (w : ℕ) (hw : w ∈ blocks) := fixed_block side index (mem_Ico.mp hw).1
  obtain ⟨T,stop⟩ := finite_max each
  refine ⟨T,?_⟩
  rintro m late ⟨t,a,j,u,d,fit,tr,old,seed⟩
  have lim : t ≤ extent m 2 := by rwa [half_range tr.late]
  obtain ⟨w,_,form,_,info⟩ := tr.sample index lim
  exact stop m late w (mem_Ico.mpr ⟨info.pos,info.maxBlock⟩) t a j u d fit tr old seed form

theorem escapes (I : ℕ) : ∃ T : ℕ, ∀ m ≥ T, ∀ b ≤ 1, ∀ i ≥ 4, AtSample b i m → I < i := by
  have each (b : ℕ) (hb : b ∈ Icc 0 1) :=
    finite_max (s:=Icc 4 I) fun i hi => fixed_sample (mem_Icc.mp hb).2 (mem_Icc.mp hi).1
  obtain ⟨T,stop⟩ := finite_max each
  refine ⟨T,?_⟩
  intro m high b side i low live
  by_contra! small
  exact stop m high b (mem_Icc.mpr ⟨Nat.zero_le _,side⟩) i (mem_Icc.mpr ⟨low,small⟩) live

end Stripes.Fixed

import Ten

/- The endpoint witnesses never use more than 100 ppb per closing,
   even against a proposed plan with a larger allowance somewhere.
   This makes the lower bound valid beyond the small-signal certificate. -/
noncomputable section
namespace Basket
open Ten Wake Flow Edges Travel Drain Leaky Reset Gentle ExamplePrice

def kicks (v z : ℕ → ℝ) := ∀ i, |z i| ≤ pp*v i
def reach (v : ℕ → ℝ) (f x : ℝ) :=
  ∃ t z, permitted t ∧ kicks v z ∧ Meet.feasible f t z ∧ Wake.level f t z 17 = x

def covers (v : ℕ → ℝ) (w : ℝ) :=
  ∀ f t z, source f → permitted t → kicks v z → Meet.feasible f t z →
    |Wake.level f t z 17 - states 25 f t 17| ≤ pp*w

def reads (v : ℕ → ℝ) := legal v ∧
  ∃ E t, 0 < E ∧ Paid false 0 (fun _ => 3) (tariff v) E ∧
    ∀ x y, reach v b x → reach v a y → Meter.Meets noise E x y t

def lo (v : ℕ → ℝ) := left + pp*spread v
def hi (v : ℕ → ℝ) := right - pp*spread v

theorem guard {v z : ℕ → ℝ} (hn : narrow v) (hz : kicks v z) : guarded z := by
  intro i
  exact (hz i).trans ((mul_le_mul_of_nonneg_left (hn i) pp_pos.le).trans (by norm_num [pp]))

theorem width {v z : ℕ → ℝ} (hz : kicks v z) :
    |shift z 17| ≤ pp*spread v := by
  have l := Flow.monotone (z:=fun i => -(pp*v i)) (w:=z) (fun i => (abs_le.mp (hz i)).1)
  have h := Flow.monotone (z:=z) (w:=fun i => pp*v i) (fun i => (abs_le.mp (hz i)).2)
  rw [ten_weights,abs_le]
  unfold spread early late
  unfold plus minus at l h ⊢
  constructor <;> linarith [l.1,l.2,h.1,h.2]

theorem covers_all {v : ℕ → ℝ} (hn : narrow v) : covers v (spread v) := by
  intro f t z hf ht hz _
  rw [add_shift ht (guard hn hz) hf 17 le_rfl,add_sub_cancel_left]
  exact width hz

def target (v : ℕ → ℝ) (i : ℕ) :=
  if i = 14 ∨ i = 15 then -(pp*v i) else pp*v i

theorem drives {v : ℕ → ℝ} (h : legal v) :
    ∃ z, kicks v z ∧ kicks v (fun i => -z i) ∧ guarded z ∧
      guarded (fun i => -z i) ∧ shift z 17 = pp*spread (cap v) ∧
      shift (fun i => -z i) 17 = -(pp*spread (cap v)) := by
  have t : kicks (cap v) (target (cap v)) := by
    intro i
    have p := mul_pos pp_pos (cap_pos h i)
    unfold target
    split <;> simp [abs_of_pos p]
  have k : kicks v (target (cap v)) :=
    fun i => (t i).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) pp_pos.le)
  have g := guard (cap_small v) t
  refine ⟨_,k,fun i => by rw [abs_neg];exact k i,g,fun i => by rw [abs_neg];exact g i,?_,?_⟩
  all_goals rw [ten_weights]; norm_num [spread,early,late,plus,minus,target]; ring

theorem edges {v : ℕ → ℝ} (h : legal v) :
    reach v b (lo (cap v)) ∧ reach v a (hi (cap v)) := by
  obtain ⟨z,k,j,g,f,u,w⟩ := drives h
  obtain ⟨t,ht,x⟩ := attained (f:=b) (Or.inr rfl) 17 le_rfl true
  obtain ⟨s,hs,y⟩ := attained (f:=a) (Or.inl rfl) 17 le_rfl false
  refine ⟨⟨t,z,ht,k,fun _ i => (stable ht g (Or.inr rfl) i).2,?_⟩,
    ⟨s,_,hs,j,fun _ i => (stable hs f (Or.inl rfl) i).2,?_⟩⟩
  · rw [add_shift ht g (Or.inr rfl) 17 le_rfl,x,u];rfl
  · rw [add_shift hs f (Or.inl rfl) 17 le_rfl,y,w,hi,sub_eq_add_neg];rfl

theorem must_cover {v : ℕ → ℝ} (h : legal v) {w : ℝ} (hc : covers v w) :
    spread (cap v) ≤ w := by
  obtain ⟨z,k,_,g,_,eq,_⟩ := drives h
  have p : permitted (fun _ => 1) := Back.no_wobble _
  have d : source b := Or.inr rfl
  have u := hc b _ z d p k (fun _ i => (stable p g d i).2)
  rw [add_shift p g d 17 le_rfl,add_sub_cancel_left,eq] at u
  exact le_of_mul_le_mul_left ((le_abs_self _).trans u) pp_pos

theorem endpoints {v : ℕ → ℝ} (n : narrow v) {x y : ℝ}
    (u : reach v b x) (w : reach v a y) : x ≤ lo v ∧ hi v ≤ y := by
  obtain ⟨t,z,ht,hz,_,rfl⟩ := u
  obtain ⟨s,q,hs,hq,_,rfl⟩ := w
  rw [add_shift ht (guard n hz) (Or.inr rfl) 17 le_rfl,
      add_shift hs (guard n hq) (Or.inl rfl) 17 le_rfl,lo,hi,sub_eq_add_neg]
  exact ⟨add_le_add (encloses ht (Or.inr rfl) 17 le_rfl).2 (abs_le.mp (width hz)).2,
    add_le_add (encloses hs (Or.inl rfl) 17 le_rfl).1 (abs_le.mp (width hq)).1⟩

theorem gap_eq (v : ℕ → ℝ) : hi v-lo v = 2*pp*(halfGap-spread v) := by
  unfold hi lo halfGap pp
  ring

theorem ordered (v : ℕ → ℝ) : lo v < hi v ↔ spread v < halfGap := by
  rw [← sub_pos,gap_eq,mul_pos_iff_of_pos_left (by norm_num [pp] : 0 < 2*pp),sub_pos]

theorem compare {v : ℕ → ℝ} (h : spread v < halfGap) :
    Meter.energy noise (lo v) (hi v) = bill (spread v) := by
  rw [Meter.energy,gap_eq,bill,J]
  have p := sub_pos.mpr h
  have q := pp_pos
  field_simp
  ring

theorem necessary {v : ℕ → ℝ} (h : reads v) :
    spread (cap v) < halfGap ∧ spend v + bill (spread (cap v)) ≤ B 3 := by
  obtain ⟨paid,E,t,p,m,g⟩ := h
  obtain ⟨x,y⟩ := edges paid
  have k := g _ _ x y
  have lt := k.1.trans k.2.1
  have q := (ordered _).mp lt
  have b := (Meter.best_read lt p.le).mp ⟨t,k⟩
  rw [compare q] at b
  exact ⟨q,by linarith [(paid_iff paid E).mp m]⟩

theorem sufficient {v : ℕ → ℝ} (h : legal v) (n : narrow v)
    (q : spread v < halfGap) (ok : spend v + bill (spread v) ≤ B 3) : reads v := by
  have p : 0 < bill (spread v) := div_pos Ten.noise_pos (sq_pos_of_pos (sub_pos.mpr q))
  have z := (Meter.best_read ((ordered _).mpr q) p.le).mpr (compare q).le
  obtain ⟨t,u⟩ := z
  exact ⟨h,_,t,p,(paid_iff h _).mpr (by linarith),fun _ _ x y =>
    widen p.le u (endpoints n x y).1 (endpoints n x y).2⟩

end Basket

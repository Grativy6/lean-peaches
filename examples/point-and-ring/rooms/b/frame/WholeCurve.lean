import TiltPrice

/-! Which claim is supported by an entire exact instrument-frame curve? -/
noncomputable section
namespace RingLab.Frame
open Real CleanPeaches.Layer CleanPeaches.CorpusReceipt

abbrev World (V W d : ℝ) :=
  {z : Profile × ℝ // V ≤ |z.1.v| ∧ |z.1.u| ≤ W ∧ |z.2| ≤ d}

variable {V W d : ℝ}

def curve (z : World V W d) (t : ℝ) := speed z.val.1 (t+z.val.2)
def positive (z : World V W d) := 0<z.val.1.v

theorem hidden (hv : 0<V) (hd : 0≤d) (bad : effective V W d≤0) :
    ∃ z : World V W d, OpenAt curve (fun _ => ()) positive z ∧
      ¬Decodes (curve (V:=V) (W:=W) (d:=d)) positive (fun _ => ()) := by
  obtain ⟨x,y,δ,a,b,u,v,lo,le,same⟩ := identical hv hd bad
  let i : World V W d := ⟨(x,δ),by
    simp only [a,abs_of_pos hv,abs_of_nonneg lo]
    exact ⟨le_rfl,u,le⟩⟩
  let j : World V W d := ⟨(y,-δ),by
    simp only [b,abs_neg,abs_of_pos hv,abs_of_nonneg lo]
    exact ⟨le_rfl,v,le⟩⟩
  have eq : curve i=curve j := funext same
  exact ⟨i,that_does_not_follow eq rfl (show 0<x.v by linarith) (show ¬0<y.v by linarith)⟩

/-- With no ceiling on the cross component, every positive angular
uncertainty permits two opposite signs with exactly the same whole curve. -/
theorem no_ceiling (hv : 0<V) (hd : 0<d) :
    ∃ W≥0, ∃ z : World V W d, OpenAt curve (fun _ => ()) positive z := by
  let δ := min d (π/8)
  have pos : 0<δ := lt_min hd (by linarith [pi_pos])
  have bound : δ≤π/8 := min_le_right _ _
  have c := cos_nonneg_of_mem_Icc (show 4*δ ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],by linarith⟩)
  have s := sin_pos_of_pos_of_lt_pi (by linarith : 0<4*δ) (by linarith [pi_pos])
  let W := V*cos (4*δ)/sin (4*δ)
  have bad : effective V W d≤0 := by
    change V*cos (4*δ)-W*sin (4*δ)≤0
    rw [show W*sin (4*δ)=V*cos (4*δ) from div_mul_cancel₀ _ s.ne']
    linarith
  obtain ⟨z,test,_⟩ := hidden hv hd.le bad
  exact ⟨W,div_nonneg (mul_nonneg hv.le c) s.le,z,test⟩

#print axioms hidden
#print axioms no_ceiling

end RingLab.Frame

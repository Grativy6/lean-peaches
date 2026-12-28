import Original
open WireFrame FindPins
namespace FirstMiss
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def sample : Seq := [1547,659,1299,1187,1301]
def wrong : Seq := [1,3,2,0,4]
def c := signatures sample
def valid (p : Seq) := decide ((c.map (rowcode p)).Perm c)
def together (s : Seq) := (c.filter fun x => s.all (fun i => bit x i == 1)).length

theorem sample_law : Indexed sample :=
  ⟨roster_check (by decide +kernel), fit_check (by decide +kernel)⟩
theorem check_law : (orders 5 (List.range 5)).filter valid =
    [[0,1,2,3,4],[3,1,2,0,4]] := by decide +kernel

theorem exact_law (p : Seq) (r : p.Perm (List.range 5)) :
   (c.map (rowcode p)).Perm c ↔ p=[0,1,2,3,4] ∨ p=[3,1,2,0,4] := by
  have t := enumerates_orders r
  rw [r.length_eq,List.length_range] at t
  have m := List.mem_filter (p:=valid) (as:=orders 5 (List.range 5)) (x:=p)
  rw [check_law] at m
  simpa [t,valid] using m.symm

theorem omitted_law :
   together [0,2,3]=3 ∧ together ([0,2,3].map fun i => wrong[i]?.getD 5)=2 ∧
    8∈c ∧ rowcode wrong 8=2 ∧ 2∉c ∧ valid wrong=false := by decide +kernel
end FirstMiss

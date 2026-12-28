import PrivateLabels

namespace NineLabels
open Layouts ThreeMarks PrivateLabels
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192



-- X1, X2, X4 and X6 stay in every row. X3, X5, X8 and X9 take turns.
def stem : Nat := 1+2+8+32
def quartet : List Nat := [stem ||| 4, stem ||| 16, stem ||| 128, stem ||| 256]
def quintet : List Nat := [107,110,122,234,362]
def family : Nat → List Nat
  | 1 => [405]
  | 2 => [151,279]
  | 3 => [31,143,271]
  | 4 => quartet
  | 5 => quintet
  | _ => []

def checked (n : Nat) (xs : List Nat) :=
  unique xs && (xs.length == n) && xs.all (fun m => decide (m<2048) && five m) &&
  (weight (pool xs) == n+4) && subset (pool xs) 511 && subset key (pool xs) &&
  (drops xs).all (fun ys => !(subset key (pool ys)))

theorem window_law : winners.filter (fun w => subset w 511)=[key] := by decide +kernel

theorem each_law (n : Nat) (l : 1≤n) (u : n≤5) : checked n (family n)=true := by
  have e : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem unpack_law (n : Nat) (xs : List Nat) (h : checked n xs=true) :
    xs.Nodup ∧ xs.length=n ∧ (∀ x,x∈xs → x∈designs) ∧
    weight (pool xs)=n+4 ∧ subset (pool xs) 511=true ∧ subset key (pool xs)=true ∧
    (∀ ys,ys∈drops xs → subset key (pool ys)=false) := by
  unfold checked at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨nodup,len⟩,ok⟩,size⟩,zone⟩,contains⟩,fails⟩ := h
  refine ⟨Layouts.unique_law _ nodup,len,?_,size,zone,contains,?_⟩
  · intro x m
    have f := List.all_eq_true.mp ok x m
    simp only [Bool.and_eq_true,decide_eq_true_eq] at f
    exact List.mem_filter.mpr ⟨(grid_law x).mpr f.1,f.2⟩
  intro ys g
  simpa only [Bool.not_eq_true'] using (List.all_eq_true.mp fails ys g)

theorem quartet_law :
    quartet=[47,59,171,299] ∧ pool quartet=447 ∧ weight (pool quartet)=8 ∧
    (drops quartet).map pool=[443,431,319,191] ∧
    winners.filter (fun w => subset w (pool quartet))=[key] ∧
    (47 ||| 59 : Nat)=63 ∧ weight 63=6 := by decide +kernel

theorem shadows_law :
    (drops quartet).map (fun xs => maximal.filter (fun m => subset (pool xs) m)) =
      [[507],[495],[383],[255]] := by decide +kernel

theorem fifth_law : pool quintet=511 ∧ weight 511=9 ∧
    (drops quintet).map pool=[510,507,495,383,255] ∧ weight key=5 ∧ key=405 := by decide +kernel
end NineLabels

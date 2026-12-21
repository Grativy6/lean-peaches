import Reset
noncomputable section
namespace Price
open Reset
open Edges Travel Drain Leaky Tubes ExamplePrice
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

theorem levels : 0.4174321592313 < left ∧ left < 0.4174321592314 ∧
    0.4178153401053 < right ∧ right < 0.4178153401054 := by
  norm_num [left,right,edge,prior,top,act,plan,speed,rate,S,Cross.splitRate,
    a,b,FirstBits.fast,FirstBits.slow,Ledger.bank,Rhythm.lo,Rhythm.hi]

theorem prices :
    0.61067268551 < fixedBill ∧ fixedBill < 0.61067268552 ∧
    0.61067057125 < bestBill ∧ bestBill < 0.61067057127 := by
  norm_num [fixedBill,oldMark,bestBill,Meter.energy,noise,kB,left,right,edge,prior,
    top,act,plan,speed,rate,S,Cross.splitRate,a,b,FirstBits.fast,FirstBits.slow,
    Ledger.bank,Rhythm.lo,Rhythm.hi,max_def]

theorem factors :
    0.00951121338844 < Bucket.bank speed 1 16 ∧ Bucket.bank speed 1 16 < 0.00951121338845 ∧
    0.00535374810145 < weight false ∧ weight false < 0.00535374810148 := by
  norm_num [weight,credits,charged,due,stroke,plan,Bucket.bank,Power.series,
    speed,rate,S,Cross.splitRate,unitPrice,mc2,Rhythm.lo]

end Price

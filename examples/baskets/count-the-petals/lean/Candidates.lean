import Sunflower

namespace Candidates
open Layouts ThreeMarks PrivateLabels Petals Sunflower 
set_option maxHeartbeats 36000000
set_option maxRecDepth 12288



-- A team is coded by (union, core). The independent finite scan uses neither list.
abbrev Code := Nat × Nat
def quartets : List Code := [
  (447,43), (447,46), (447,58), (447,170), (447,298), (479,75),
  (479,78), (479,90), (479,202), (479,330), (503,99), (503,102),
  (503,114), (503,226), (503,354), (509,105), (509,108), (509,120),
  (509,232), (509,360), (763,120), (765,120), (766,120), (831,43),
  (831,46), (831,58), (831,298), (831,554), (863,75), (863,78),
  (863,90), (863,330), (863,586), (887,99), (887,102), (887,114),
  (887,354), (887,610), (893,105), (893,108), (893,120), (893,360),
  (893,616), (943,298), (955,297), (955,298), (955,312), (955,424),
  (955,808), (958,298), (958,300), (958,312), (958,424), (958,808),
  (987,344), (990,344), (1003,297), (1003,298), (1003,360), (1003,424),
  (1003,808), (1005,360), (1006,298), (1006,300), (1006,360), (1006,424),
  (1006,808), (1011,368), (1014,368), (1151,43), (1151,46), (1151,58),
  (1151,106), (1151,1066), (1406,120), (1529,432), (1530,306), (1530,312),
  (1530,368), (1530,432), (1530,1328), (1786,688), (1914,306), (1914,312),
  (1914,368), (1914,816), (1914,1328), (1966,904), (1977,432), (2010,912),
  (2026,928), (2033,417), (2033,432), (2033,480), (2033,928), (2033,1440)]
def quintets : List Code := [
  (511,106), (895,106)]

def ofWeight (n : Nat) := grid.filter (fun t => weight t == n)
def hits (u : Nat) := winners.filter (fun w => subset w u)
def admits (u c : Nat) := subset c u && (hits u).all (fun w => (c ||| w) == u)

def scan (n : Nat) : List Code :=
  ((ofWeight (n+4)).filter containsWinner).flatMap fun u =>
    ((ofWeight 4).filter (admits u)).map (fun c => (u,c))

theorem census4_law : scan 4 = quartets := by decide +kernel
theorem census5_law : scan 5 = quintets := by decide +kernel
end Candidates

/- The numeric addresses in the interface. Bits are in the order PCQ.
   These finite counts do not assume that proof names are distinct. -/
namespace TripleCases

def first (n : Nat) := n / 64
def middle (n : Nat) := (n / 8) % 8
def last (n : Nat) := n % 8
def report (n : Nat) := first n ||| middle n ||| last n
def distinct (n : Nat) : Bool :=
  first n != middle n && middle n != last n && first n != last n

def ordered (n : Nat) : Bool := first n ≤ middle n && middle n ≤ last n
def kept : List Nat := (List.range 512).filter fun n => report n == 7

theorem concatenate : ∀ n : Fin 512,
    64 * first n + 8 * middle n + last n = n.val := by
  intro n
  unfold first middle last
  omega

theorem actual_full : kept.length = 343 := by decide +kernel

theorem distinct_names : (kept.filter distinct).length = 264 := by decide +kernel

theorem sorted_names : (kept.filter ordered).length = 71 := by decide +kernel

theorem sorted_distinct : (kept.filter (fun x => distinct x && ordered x)).length = 44 := by
  decide +kernel

def flips : List Nat := [256,128,64,32,16,8,4,2,1]

def forward (n : Nat) : Nat :=
  (flips.filter fun m => n < (n ^^^ m) && report (n ^^^ m) == 7).length

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem kept_edges : (kept.map forward).sum = 1323 := by decide +kernel

end TripleCases

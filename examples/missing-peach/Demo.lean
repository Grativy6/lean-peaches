import MissingPeach
open MissingPeach MissingPeach.Examples

/-!
Run with `lake env lean Demo.lean`. In these rows IDs 0, 1, 2, 3 stand for
A, B, C, D. The arithmetic weights in the checksum are 1, 2, 3, 4.
-/
def row (h : History Doc) :=
  (h.before, h.after, parity h.before, checkBit false (observe parity h),
    checksum h.before, identify (observe checksum h))

#eval row untouched
#eval row missingA
#eval row missingD
#eval row lastCandidate
#eval row otherPosition

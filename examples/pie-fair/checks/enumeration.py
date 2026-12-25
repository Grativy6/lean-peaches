"""Cross-check PieFair.decode and PieFair.walk against direct cyclic sums.

For every board with 1 to 7 signs in {-1, 0, 1, 2, 3}, any nonnegative
solution satisfies 0 <= x[i] <= x[i] + x[(i+1) % n] <= 3. Thus the
Cartesian product {0, 1, 2, 3}^n covers every possible solution, including
the one-stall case. The Python oracle uses only these sums.
"""
import argparse
from collections import defaultdict
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

ORIGINAL = Path(__file__).resolve().parent.parent / 'original' / 'PieFair.lean'
SIGNS = range(-1, 4)
SIZES = range(1, 8)

# Print one JSON-compatible list per board. Each walk includes its closing entry.
DRIVER = """import PieFair
open PieFair

def reportBoard (signs : List Int) : IO Unit := do
  let n := signs.length
  let r : Row := fun i => signs[i]?.getD 0
  let b := PieFair.decode n r
  let rows := (List.range (b.hi - b.lo + 1).toNat).map fun j =>
    (List.range (n+1)).map (PieFair.walk r (b.lo + Int.ofNat j))
  IO.println (signs :: [b.lo, b.hi] :: rows)

def sweepBoards (prefixRev : List Int) : Nat → IO Unit
  | 0 => reportBoard prefixRev.reverse
  | k+1 => do
    for d in SIGNS do
      sweepBoards (d :: prefixRev) k

def doSweep : IO Unit := do
  for n in SIZES do
    sweepBoards [] n

#eval IO.FS.withFile "rows.txt" .write fun h =>
  IO.withStdout (IO.FS.Stream.ofHandle h) doSweep
"""


def run_lean(source, lean):
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / 'PieFair.lean').write_bytes(source.read_bytes())
        driver = DRIVER.replace('SIGNS', str(list(SIGNS))).replace('SIZES', str(list(SIZES)))
        (folder / 'Sweep.lean').write_text(driver, encoding='utf-8')
        env = dict(os.environ, LEAN_PATH=tmp)
        for args in (['-o', 'PieFair.olean', 'PieFair.lean'], ['Sweep.lean']):
            proc = subprocess.run([lean, '-j1', '-DwarningAsError=true', *args], cwd=folder,
                                  env=env, stdout=subprocess.PIPE, text=True)
            if proc.returncode:
                raise SystemExit(proc.stdout[-2000:] or f'Lean exited with code {proc.returncode}')
        return iter((folder / 'rows.txt').read_text().splitlines())


def check(output):
    totals = [0] * 5
    print(' n    boards  impossible  unique  ambiguous  with_negative_sign')
    for n in SIZES:
        solutions = defaultdict(list)
        for x in product(range(max(SIGNS) + 1), repeat=n):
            r = tuple(x[i] + x[(i+1) % n] for i in range(n))
            if all(s in SIGNS for s in r):
                solutions[r].append([*x, x[0]])

        counts = [0] * 5
        for signs in product(SIGNS, repeat=n):
            line = next(output, None)
            if line is None:
                raise SystemExit(f'Lean output ended before {signs}')
            board, (lo, hi), *rows = json.loads(line)
            if tuple(board) != signs:
                raise SystemExit(f'Expected signs {signs}, received {board}')
            expected = solutions.get(signs, [])
            # Direct enumeration visits rows in increasing first-stall order.
            starts = [x[0] for x in expected]
            if starts != list(range(lo, hi+1)) or rows != expected:
                raise SystemExit(f'{signs}: expected {expected}, got [{lo}, {hi}] and {rows}')
            counts[0] += 1
            counts[1 + min(2, len(expected))] += 1
            counts[4] += min(signs) < 0
        totals = [a + b for a, b in zip(totals, counts)]
        print(f'{n:2}  {counts[0]:8}  {counts[1]:10}  {counts[2]:6}  {counts[3]:9}  {counts[4]:18}')
    if next(output, None) is not None:
        raise SystemExit('Unexpected extra Lean output')
    print(f'OK for all {totals[0]} boards with signs in {list(SIGNS)}.')
    print(f'{totals[1]} impossible, {totals[2]} unique, {totals[3]} ambiguous. '
          f'{totals[4]} boards contain a negative sign.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, nargs='?', default=ORIGINAL)
    parser.add_argument('--lean', default='lean', help='Lean executable on PATH or absolute path')
    options = parser.parse_args()
    check(run_lean(options.source, options.lean))

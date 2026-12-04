"""Concrete Lean obligations for the caller's inputs and the reported observation."""

from fractions import Fraction
import hashlib
from pathlib import Path
import subprocess
import tempfile


def zi(n):
    return f"({int(n)} : ℤ)"


def rat(n):
    r = Fraction(n)
    return f"(({r.numerator} : ℚ) / {r.denominator})"


def row_claims(args, edit, before, after):
    coefficients, values = args[::2], args[1::2]
    n = len(coefficients)
    field, pos, value = edit
    i = int(pos) - 1
    r = "![" + ",".join(zi(x) for x in coefficients) + "]"
    v = "![" + ",".join(zi(x) for x in values) + "]"
    new_r = (
        f"Function.update r ({i} : Fin {n}) {zi(value)}"
        if field == "coefficient"
        else "r"
    )
    new_v = (
        f"Function.update v ({i} : Fin {n}) {zi(value)}"
        if field == "coordinate"
        else "v"
    )
    b, a = zi(before["reading"]), zi(after["reading"])
    returns = "" if after["return_holds"] is True else "¬ "
    law = f"SignedEdit.{field} r v ({i} : Fin {n}) {zi(value)}"
    fixed = (
        f"r {i} * ({zi(value)} - v {i})"
        if field == "coordinate"
        else f"({zi(value)} - r {i}) * v {i}"
    )
    return f"""
private def r : Fin {n} → ℤ := {r}
private def v : Fin {n} → ℤ := {v}
private def nextR : Fin {n} → ℤ := {new_r}
private def nextV : Fin {n} → ℤ := {new_v}
example : rowSum r v = {b} := by decide
example : rowSum nextR nextV - rowSum r v = {fixed} := {law}
example : rowSum nextR nextV = {a} := by decide
example : {returns}IntegerRow.Returns {a} nextV := by
  rw [IntegerRow.returns_iff]
  decide
"""


def fibre_claims(args, edit, after):
    side, anchor, shift = args[0], int(args[1]), int(args[2])
    samples = {}
    for item in args[3:]:
        addr, mass = item.split("=")
        samples[int(addr)] = Fraction(mass)
    field, *args = edit
    if field == "shift":
        shift = int(args[0])
    elif field in ("old-address", "new-address"):
        side, anchor = field.split("-")[0], int(args[0])
    elif field == "unmeasure":
        del samples[int(args[0])]
    else:
        samples[int(args[0])] = Fraction(args[1])
    old, new = zi(after["old_address"]), zi(after["new_address"])
    original_anchor = old if side == "old" else new
    result = f"example : {original_anchor} = {zi(anchor)} ∧ {old} + {zi(shift)} = {new} := by decide\n"
    observation = "none"
    for addr, mass in samples.items():
        observation = f"if a = {zi(addr)} then some {rat(mass)} else ({observation})"
    variable = "a" if samples else "_"
    result += f"private def recorded ({variable} : ℤ) : Option ℚ := {observation}\n"
    if after["mass"] is None:
        nonnegative = (
            "simp only [a₀, a₁, recorded]\n  split_ifs <;> norm_num"
            if samples
            else "norm_num [a₀, a₁, recorded]"
        )
        result += f"""
private def a₀ (i : ℤ) : ℚ := (recorded i).getD 0
private def a₁ (i : ℤ) : ℚ := (recorded i).getD 1
example (i : ℤ) (q : ℚ) (sample : recorded i = some q) :
    a₀ i = q ∧ a₁ i = q := by simp [a₀, a₁, sample]
example (i : ℤ) : 0 ≤ a₀ i ∧ 0 ≤ a₁ i := by
  {nonnegative}
example : a₀ ({new} - {zi(shift)}) = 0 ∧ a₁ ({new} - {zi(shift)}) = 1 := by norm_num [a₀,a₁,recorded]
"""
    else:
        reported = rat(after["mass"])
        result += f"""
example : recorded {old} = some {reported} := by norm_num [recorded]
example (f g : ℤ → ℚ) (matched : ∀ w, f w = g (w + {zi(shift)}))
    (observed : f {old} = {reported}) : g {new} = {reported} := by
  rw [Address.old_at_new f g {zi(shift)} {new} matched]
  exact observed
"""
    return result


def claims(key, args, edit, before, after):
    field, *new = edit
    if key == "row.bundles":
        return row_claims(args, edit, before, after)
    if key == "fibre.address":
        return fibre_claims(args, edit, after)
    if key == "row.slope":
        values = list(map(int, args))
        values[{"old-reading": 0, "displacement": 1, "new-reading": 2}[field]] = int(
            new[0]
        )
        old, step, end = map(zi, values)
        equation = f"{end} = {old} + a * {step}"
        kind = after["compatible_coefficients"]
        if kind == "any":
            return f"example (a : ℤ) : {equation} := by ring\n"
        if kind == "none":
            return f"example : ¬ ∃ a : ℤ, {equation} := by rw [SignedEdit.compatible]; decide\n"
        if kind != "one":
            raise ValueError("Unknown compatibility claim.")
        return f"example (a : ℤ) : {equation} ↔ a = {zi(after['coefficient'])} := by omega\n"
    if key == "box.scale-reading":
        n, d = int(args[0]), Fraction(args[1])
        unit = Fraction(args[-1])
        upper = len(args) == 4
        if field == "dimension":
            n = int(new[0])
        elif field == "factor":
            d = Fraction(new[0])
        else:
            upper, unit = field == "at-most", Fraction(new[0])
        factor = f"({rat(d)} ^ ({n} - 1 : ℕ))"
        term = after["upper_bound" if upper else "integral"]
        op = "≤" if upper else "="
        result = f"example : {factor} = {rat(after['factor'])} := by norm_num\n"
        result += f"example (u t : ℚ) (h : u {op} {rat(unit)}) (law : t = {factor} * u) : t {op} {rat(term)} := by\n"
        if upper:
            return (
                result
                + f"  rw [law]\n  calc\n    _ ≤ {factor} * {rat(unit)} := mul_le_mul_of_nonneg_left h (by positivity)\n    _ = _ := by norm_num\n"
            )
        return result + "  norm_num [law, h]\n"
    if key == "ideal.allowance":
        n, k = map(int, args)
        if field == "index":
            n = int(new[0])
        else:
            k = int(new[0])
        volume = f"((1 / {n} : ℚ) ^ {k})"
        return f"example : {volume} = {rat(after['box_volume'])} ∧ {n} * {volume} = {rat(after['allowance'])} := by norm_num\n"
    raise ValueError(f"No concrete Lean observation for {key}.")


def check(repo, original, key, edit, report):
    manifest = repo / "checkpoints/changes.sources.sha256"
    body = manifest.read_bytes()
    if (
        "sha256:" + hashlib.sha256(body).hexdigest()
        != report["implementation"]["sha256"]
    ):
        raise ValueError(
            "The mathematical source manifest differs from the one in the change record."
        )
    pins = {p: s for s, p in (row.split("  ", 1) for row in body.decode().splitlines())}
    for name in (
        "lean-toolchain",
        "lake-manifest.json",
        "CleanPeaches/Ledger.lean",
        "CleanPeaches/Row.lean",
        "CleanPeaches/Translation.lean",
        "CleanPeaches/Translation/IntegerRow.lean",
        "CleanPeaches/Translation/SignedEdit.lean",
        "CleanPeaches/Translation/Address.lean",
    ):
        if hashlib.sha256((repo / name).read_bytes()).hexdigest() != pins[name]:
            raise ValueError(f"The source of {name} differs from the recorded release.")
    code = (
        "import CleanPeaches.Translation\nimport Mathlib.Tactic\nopen CleanPeaches\n"
        + claims(
            key,
            original["inputs"],
            edit,
            report["before"]["work"],
            report["after"]["work"],
        )
    )
    with tempfile.TemporaryDirectory(prefix="peaches-observation-") as directory:
        path = Path(directory) / "Observation.lean"
        path.write_text(code, encoding="utf-8")
        run = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(path)],
            cwd=repo,
            capture_output=True,
        )
        if run.returncode:
            raise ValueError(
                "Lean could not derive the reported observation.\n"
                + (run.stdout + run.stderr).decode("utf-8", errors="replace").strip()
            )

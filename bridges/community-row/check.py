"""Check one local substitution against a built readable community checkout.
Python 3.11+, Linux. The target tree and this repository stay unchanged.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PEACHES = HERE.parents[1]
REV = 'cd181234705059a5719c24808d66945e79a23cab'
FILE = Path('Lib/SiegelWeil/OneVector/StandardQuadrics.lean')
PINS = {
    'Ledger': '876c9c1d1722b644679ade3ff8f9713e045fba81ce9a1464557bfc7756c07aee',
    'Row': '6d17c6c124f32e5ef8caaebff3a3cd257540fd1c01ea6ce7d7c235f9f1b966c1',
    'StandardQuadrics': 'd2dfb1d4a3671839890e00254f297dae929351327b22945c7f82a7d9f3e399fa',
}

def require(test, why):
    if not test:
        raise RuntimeError(why)

def pinned(path, name):
    raw = path.read_bytes().replace(b'\r\n', b'\n')
    require(sha256(raw).hexdigest() == PINS[name], 'source changed: ' + name)
    return raw.decode()

def pilot(original):
    steps = [
        ('public import Lib.SiegelWeil.OneVector.FinitePlaceDensity\n',
         'public import Lib.SiegelWeil.OneVector.FinitePlaceDensity\nimport CleanPeaches.Row\n'),
        ("    (hc : ∀ z : A, (∀ j, z * w' (inr j) ∈ P.integers) ↔ c.val * z ∈ P.integers)\n", ''),
        ("    (hc : ∀ a : A, (∀ j : σ, a * w' (inr j) ∈ P.integers) ↔ c.val * a ∈ P.integers)\n", ''),
        ("  have hcu : c.val * u.val ∈ P.integers := (hc u).1 fun j ↦ hw' (inr j)",
         """  have hcu : c.val * u.val ∈ P.integers :=
    CleanPeaches.row_implication P.integers.toSubsemiring
      (r := r) (v := fun j : σ ↦ w' (inr j)) (c := c.val) (u := u.val)
      hr hrv (fun j ↦ hw' (inr j))"""),
        ("b x u ↑t w₁ w' a hr hrv hc hx", "b x u ↑t w₁ w' a hr hrv hx"),
        ("T b x u t w' hr hrv hc hx", "T b x u t w' hr hrv hx"),
    ]
    for old, new in steps:
        require(original.count(old) == 1, 'anchor changed: ' + old)
        original = original.replace(old, new)
    require('Set.ext hc' in original, 'content-index equivalence lost')
    return original

def run(repo, tmp):
    def command(*args, check=True, env=None):
        result = subprocess.run(args, cwd=repo, env=env, check=False,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if check and result.returncode:
            sys.stderr.write(result.stdout)
            result.check_returncode()
        return result

    require(command('git', 'rev-parse', 'HEAD').stdout.strip() == REV, 'wrong community pin')
    command('git', 'diff', '--quiet', 'HEAD', '--', 'src', 'scripts/CompareDecls.lean',
            'lakefile.toml', 'lake-manifest.json', 'lean-toolchain')
    before = repo / '.lake/build/lib/lean' / FILE.with_suffix('.olean')
    require(before.exists(), 'run lake exe cache get and lake build first')
    print('Readable source', REV)
    print(command('lean', '--version').stdout.strip())
    code = pilot(pinned(repo / 'src' / FILE, 'StandardQuadrics'))
    inputs = tmp / 'input'
    local = tmp / 'deps'
    (inputs / 'CleanPeaches').mkdir(parents=True)
    (local / 'CleanPeaches').mkdir(parents=True)
    lp = command('lake', 'env', 'printenv', 'LEAN_PATH').stdout.strip()
    env = dict(os.environ, LEAN_PATH=str(local) + os.pathsep + lp)
    lean = ('lean', '-j2', '--tstack=400000', '-DwarningAsError=true', '--root=' + str(inputs))
    for name in ['Ledger', 'Row']:
        rel = Path('CleanPeaches') / (name + '.lean')
        (inputs / rel).write_text(pinned(PEACHES / rel, name), encoding='utf-8')
        command(*lean, '-o', local / rel.with_suffix('.olean'), inputs / rel, env=env)
        print('PASS unedited', rel)
    file = inputs / FILE
    file.parent.mkdir(parents=True)
    file.write_text(code, encoding='utf-8')
    after = tmp / 'trial' / FILE.with_suffix('.olean')
    after.parent.mkdir(parents=True)
    command(*lean, '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
            '-DmaxSynthPendingDepth=3', '-Dpp.unicode.fun=true', '-DmaxHeartbeats=200000',
            '-o', after, file, env=env)
    print('PASS translated caller', FILE)
    diff = command('lean', '--run', 'scripts/CompareDecls.lean', before, after, check=False, env=env)
    expect = {'type changed _private.Lib.SiegelWeil.OneVector.StandardQuadrics.0.New.Floors.IntegralPlace.'+n
              for n in ['flatChart_hyperbolicGram_add_shift_mem_coordinateBox_iff',
                        'lintegral_boxQuadricFibre_add_eq']}
    require(diff.returncode == 1 and set(diff.stdout.splitlines()) == expect, diff.stdout)
    print('PASS only the two private translation signatures changed under CompareDecls')
    print(command('lean', '--run', HERE / 'Edges.lean', before, after,
                  repo / '.lake/build/lib/lean', HERE / 'upstream-path.json', env=env).stdout.strip())
    command('git', 'diff', '--quiet', 'HEAD', '--', 'src')
    print('PASS community checkout unchanged')

if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: python3 check.py PATH_TO_BUILT_COMMUNITY_REPO')
    with TemporaryDirectory(prefix='row-bridge-') as d:
        run(Path(sys.argv[1]).resolve(), Path(d).resolve())

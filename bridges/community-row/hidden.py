"""Replay automatic simp uses on a built checkout of the readable RH source.

Python 3.11+, git, Linux and the checkout's pinned Lean. No checkout edits.
Use --case 4 for the cross-file example. Add --inventory for the two
name searches and the reachability check, which imports Main separately.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

PIN = 'cd181234705059a5719c24808d66945e79a23cab'
# Rule, module where it is used, original location, expected first error.
CASES = [
    ('New.intGL.toMatrix_apply', 'Lib.General.Groups.CongruenceSubgroups', 244, 'Tactic'),
    ('New.DiscreteUnits.val_ofBase', 'Lib.ClassField.GaloisCohomology.KummerCyclicClasses',
     743, 'Type mismatch'),
    ('New.Heisenberg.IsVacuum.zero_apply', 'Lib.Weil.Construction.HeisenbergModel',
     545, 'Type mismatch'),
    ('New.valRingCp.algebraMap_apply', 'Lib.PadicHodge.PeriodRings.AxTheorem', 182, 'Type mismatch'),
    ('New.QuadField.coe_betaK', 'Lib.General.NumberTheory.ImaginaryQuadraticField',
     279, 'Tactic'),
    ('New.Lift.FrobGroup.snd_phi', 'Lib.PadicHodge.ArtinSchreierSequence', 432, 'unsolved goals'),
    ('New.Lift.FrobGroup.snd_inr', 'Lib.PadicHodge.ArtinSchreierSequence', 512, 'unsolved goals'),
]


def require(test, reason):
    if not test:
        raise RuntimeError(reason)


def cmd(*args, env=None):
    return subprocess.check_output(args, text=True, encoding='utf-8', env=env).strip()


def check_tree():
    require(cmd('git', 'rev-parse', 'HEAD') == PIN, 'Use community commit ' + PIN)
    cmd('git', 'diff', '--quiet', 'HEAD', '--', 'src', 'lean-toolchain', 'lakefile.toml',
        'lake-manifest.json')


def source(module):
    return Path('src', *module.split('.')).with_suffix('.lean')


def read_index(path):
    f = Path('.lake/build/lib/lean') / path.relative_to('src').with_suffix('.ilean')
    data = json.loads(f.read_text(encoding='utf-8'))
    require(source(data['module']) == path, 'Editor index mismatch at ' + str(path))
    return data


def receiver(module, line):
    ds = read_index(source(module))['decls']
    names = [n for n, loc in ds.items() if loc[0] < line <= loc[2]+1]
    require(len(names) == 1, f'Ambiguous receiver at {module} L{line}')
    return names[0]


def inventory(tmp, env):
    paths = cmd('git', 'ls-files', 'src/*.lean').splitlines()
    require(len(paths) == 818, 'Unexpected module count')
    names = {c[0] for c in CASES}
    modules = []
    for path in paths:
        data = read_index(Path(path))
        modules.append(data['module'])
        refs = data['references']
        require(len(refs) % 2 == 0, 'Unexpected index format')
        for key, record in zip(refs[::2], refs[1::2]):
            if len(key) == 3 and key[0] == 0 and key[2] in names:
                require(not record['usages'], f'Indexed use of {key[2]} in {path}')
    print(f'PASS no indexed uses of the seven rule names in {len(paths)} modules')
    files = []
    for filename, items in [('modules', modules), ('rules', sorted(names)),
                            ('consumers', [receiver(m, ln) for _, m, ln, _ in CASES])]:
        f = tmp / filename
        f.write_text('\n'.join(items) + '\n', encoding='utf-8')
        files.append(f)
    print(cmd('lean', '-j2', '--run', Path(__file__).resolve().with_name('Hidden.lean'),
              *files, env=env))


def disable(rule, path, text):
    # The imported rule is disabled in the consuming module. The six
    # same-file cases omit only the attribute line, retaining the lemma.
    lines = text.splitlines(keepends=True)
    if rule == 'New.valRingCp.algebraMap_apply':
        require(lines[173].startswith('/-- ') and 'localization' in lines[173],
                'Localization docstring moved')
        lines.insert(173, 'attribute [-simp] ' + rule + '\n')
        return ''.join(lines), 1
    loc = read_index(path)['decls'][rule]
    i = loc[4] - 1
    require(lines[i].strip() == '@[simp]', f'Unexpected attribute line for {rule}')
    lines[i] = '\n'
    return ''.join(lines), 0


def compile_case(tmp, path, text, env):
    f = tmp / path
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(text, encoding='utf-8')
    # No -o. Each call starts a fresh process on the same source path.
    return subprocess.run(['lean', '-j2', '--tstack=400000', '-DautoImplicit=false',
                           '-DrelaxedAutoImplicit=false', '-DmaxSynthPendingDepth=3',
                           '-Dpp.unicode.fun=true', '-DmaxHeartbeats=200000',
                           '--root=' + str(tmp / 'src'), str(f)], env=env, text=True,
                          encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def test(i, tmp, env):
    rule, module, line, reason = CASES[i-1]
    path = source(module)
    text = path.read_text(encoding='utf-8')
    off, shift = disable(rule, path, text)
    client = receiver(module, line)
    print(f'{i}. {rule} -> {client} (original L{line})', flush=True)
    before = compile_case(tmp, path, text, env)
    require(before.returncode == 0, before.stdout)
    failed = compile_case(tmp, path, off, env)
    restored = compile_case(tmp, path, text, env)
    require(restored.returncode == 0, restored.stdout)
    errors = re.findall(r':(\d+):\d+: error: ([^\n]+)', failed.stdout)
    require(failed.returncode == 1 and errors and int(errors[0][0]) == line + shift
            and errors[0][1].startswith(reason), f'Unexpected result for {rule}\n{failed.stdout}')
    print(f'   original PASS | rule off FAIL at L{line+shift} ({reason}) | restored PASS')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    parser.add_argument('--case', type=int, choices=range(1, 8))
    parser.add_argument('--inventory', action='store_true')
    opts = parser.parse_args()
    os.chdir(opts.checkout)
    check_tree()
    print('Community source', PIN)
    print(cmd('lean', '--version'))
    env = dict(os.environ, LEAN_PATH=cmd('lake', 'env', 'printenv', 'LEAN_PATH'))
    selected = [opts.case] if opts.case else range(1, len(CASES)+1)
    with TemporaryDirectory(prefix='simp-uses-') as folder:
        tmp = Path(folder).resolve()
        if opts.inventory:
            inventory(tmp, env)
        for i in selected:
            test(i, tmp, env)
    check_tree()
    print(f'PASS {len(selected)} isolated controls. No tracked source edits.')


if __name__ == '__main__':
    main()

"""Rebuild the clients and their exact Lean PEACHES inputs in a prepared environment."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

PIN = '8355e45d70c95d2602e2ffba03d2dc7d7fcde966'
HERE = Path(__file__).resolve().parent
UPSTREAM = ('CleanPeaches.Translation.FirstDifferent CleanPeaches.Translation.Receipts CleanPeaches.Translation.Disclosure '
            'Separate Eleven Sign Windows Price Strip Triangle Sheets ReturnPath OneCoin '
            'Retries TwoMore TwoVisits Change CleanPeaches.Translation.Continuation '
            'CleanPeaches.Translation.Trim CleanPeaches.Translation.MinimumRows '
            'Carry ThirdCall Waiting Delay Lift').split()
LOCAL = ['TravelTable', 'ThreeRows', 'OnTheLine', 'Laps', 'ManyGreen', 'Controls', 'BlockCosts', 'Sharp', 'SevenStops']


def replay(repository, temp, build, check):
    def read(name):
        return subprocess.check_output(['git', '--no-optional-locks', '-C', repository,
                                        'show', PIN + ':' + name])
    env = os.environ.copy()
    env['ELAN_TOOLCHAIN'] = read('lean-toolchain').decode().strip()
    if not env.get('LEAN_PATH'):
        raise SystemExit('Use the Mathlib environment described in MAP.md.')
    paths = [str(Path(x).resolve()) for x in env['LEAN_PATH'].split(os.pathsep) if x]
    env['LEAN_PATH'] = os.pathsep.join([str(temp), *paths])

    def run(*args):
        subprocess.run(args, cwd=temp, env=env, check=True)

    print('lean-peaches', PIN, flush=True)
    run('lean', '--version')
    for name in build:
        rel = name.replace('.', '/') + '.lean'
        file = temp / rel
        file.parent.mkdir(parents=True, exist_ok=True)
        if name in LOCAL:
            data = (HERE / rel).read_bytes()
        else:
            data = read(('' if name.startswith('CleanPeaches.') else 'examples/two-primes/') + rel)
        file.write_bytes(data)
        print(name, sha256(data).hexdigest(), flush=True)
        run('lean', '-j2', '-DautoImplicit=false', '-DwarningAsError=true', '-DmaxHeartbeats=4000000',
            '--root='+str(temp), '-o', file.with_suffix('.olean'), file)
    if check:
        run('leanchecker', '--verbose', *check)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('repo', type=Path)
    args = ap.parse_args()
    with TemporaryDirectory(prefix='two-green-') as tmp:
        replay(args.repo.resolve(), Path(tmp), UPSTREAM + LOCAL, UPSTREAM + LOCAL)

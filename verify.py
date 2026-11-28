"""Check the adapters with the toolchain and dependencies of a pinned upstream checkout."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
REGISTRY = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
SUNFLOWER = '92b516ef8e2abf66c3db7aa31438d3010bc7956f'
LEMNISCATE = 'f40d41fa0a73b47d19f36574ed06c0fab387b5f1'
PRIME_TILINGS = '7880520e81b39e48af61ebf59548ccccfe2d8371'
LEFTTOSOLVE = 'da942fcbcd485eb0c2abd945b618003f9eee41bb'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

CHECKS = {
    'registry': (REGISTRY, '.', ['FormalConjectures.ErdosProblems.«20»', 'FormalConjectures.ErdosProblems.«114»'],
                 ['Prize.Erdos20.Statement', 'Prize.Erdos20.Threshold', 'Prize.Erdos114.Statement', 'RegistryCheck'],
                 ['SunflowerThreshold.fromUniform', 'PrizeFormalizations.Erdos114.fromLevelSet']),
    '20': (SUNFLOWER, 'lean', ['OAI.Combinatorics.Sunflower.FixedBase'],
           ['Prize.Erdos20.Statement', 'Prize.Erdos20.Threshold', 'Prize.Erdos20.Proof'],
           ['PrizeFormalizations.Erdos20.solution']),
    '114': (LEMNISCATE, 'lean', ['EHP.MainTheorem'],
            ['Prize.Erdos114.Statement', 'Prize.Erdos114.Proof'],
            ['PrizeFormalizations.Erdos114.solution']),
    '634-geometry': (PRIME_TILINGS, '.', ['Erdos634.SssCongruent'],
                     ['Prize.Erdos634.Statement', 'Prize.Erdos634.Dissection'],
                     ['PrizeFormalizations.Erdos634.hasDissection', 'PrizeFormalizations.Erdos634.cut_iff_dissection']),
    '634-registry': (REGISTRY, '.', ['Mathlib'],
                     ['OMAStatements.S_erdos_634', 'Prize.Erdos634.Statement', 'Prize.Erdos634.RegistryCheck'],
                     ['PrizeFormalizations.Erdos634.matchesRegistry']),
    '634': (PRIME_TILINGS, '.', ['Erdos634.SssCongruent', 'TriangleTiling.Laczkovich.PrimeMain'],
            ['Prize.Erdos634.Statement', 'Prize.Erdos634.Dissection', 'Prize.Erdos634.Proof'],
            ['PrizeFormalizations.Erdos634.solution', 'PrizeFormalizations.Erdos634.primeClassification']),
    '634-reptiling': (PRIME_TILINGS, '.', ['Erdos634.SssCongruent', 'Erdos634.Draft.LaczFormalSWWExist'],
                      ['Prize.Erdos634.Statement', 'Prize.Erdos634.Dissection', 'Prize.Erdos634.Reptiling'],
                      ['PrizeFormalizations.Erdos634.squareMultipleCut', 'PrizeFormalizations.Erdos634.reptilingCounts',
                       'PrizeFormalizations.Erdos634.reptilingPrimeTest', 'PrizeFormalizations.Erdos634.cutOfReptilingCount']),
}


def check_modules(lean, env, modules, declarations, extra_sources=None):
    """Compile local sources in order, then audit the axioms of the compiled constants."""
    with tempfile.TemporaryDirectory() as output:
        build = Path(output)
        search_paths = [str(build), env.get('LEAN_PATH', '')]
        env = dict(env, LEAN_PATH=os.pathsep.join(filter(None, search_paths)))
        for name in modules:
            path = Path(*name.split('.'))
            target = (build / path).with_suffix('.olean')
            target.parent.mkdir(parents=True, exist_ok=True)
            source_root = ROOT
            if extra_sources and name in extra_sources:
                source_root = build
                (build / path).with_suffix('.lean').write_bytes(extra_sources[name])
            src = (source_root / path).with_suffix('.lean')
            subprocess.run([lean, '-R', source_root, '-o', target, src], cwd=source_root, env=env, check=True)
        audit = build / 'CheckPrizeAxioms.lean'
        audit.write_text('import ' + modules[-1] + '\n\n/-! Audit the compiled declarations. -/\n' + ''.join(
            '#print axioms ' + name + '\n' for name in declarations), encoding='utf8')
        result = subprocess.run([lean, audit], cwd=ROOT, env=env, capture_output=True,
                                encoding='utf8', errors='replace')
        print(result.stdout, end='')
        if result.returncode:
            raise SystemExit(result.stderr or result.returncode)
        for name in declarations:
            escaped = re.escape(name)
            match = re.search(r"'" + escaped + r"' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
            if match:
                axioms = {entry.strip() for entry in match[1].split(',') if entry.strip()}
                if axioms <= AXIOMS:
                    continue
                raise SystemExit(f'{name} uses unexpected axioms {sorted(axioms - AXIOMS)}')
            if f"'{name}' does not depend on any axioms" not in result.stdout:
                raise SystemExit(f'Missing axiom report for {name}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('problem', choices=CHECKS)
    parser.add_argument('checkout', type=Path, help='Root of the upstream Git checkout')
    parser.add_argument('--lake', default='lake', help='Lake executable for the source toolchain')
    parser.add_argument('--lefttosolve', type=Path, help='open-math-agents checkout for the 634-registry check')
    args = parser.parse_args()
    extra = {}
    if args.problem == '634-registry':
        if args.lefttosolve is None:
            parser.error('634-registry requires --lefttosolve')
        extra['OMAStatements.S_erdos_634'] = subprocess.check_output(
            ['git', 'show', LEFTTOSOLVE + ':statements/erdos-634.lean'], cwd=args.lefttosolve)
    pin, subdir, targets, modules, declarations = CHECKS[args.problem]
    checkout = args.checkout.resolve()
    current = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=checkout, text=True).strip()
    if current != pin:
        raise SystemExit(f'Expected {pin} at {checkout}, found {current}')
    project = checkout / subdir
    subprocess.run([args.lake, 'build', *('+' + target + ':olean' for target in targets)],
                   cwd=project, check=True)
    # Lake may give relative search paths. Resolve them in its own project directory.
    probe = ("import json,os; print(json.dumps([os.getenv('PATH'),"
             "[os.path.abspath(p) for p in os.getenv('LEAN_PATH','').split(os.pathsep) if p]]))")
    path, imports = json.loads(subprocess.check_output(
        [args.lake, 'env', sys.executable, '-c', probe], cwd=project, text=True))
    prefix = subprocess.check_output([args.lake, 'env', 'lean', '--print-prefix'], cwd=project, text=True).strip()
    lean = Path(prefix) / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    env = dict(os.environ, PATH=path, LEAN_PATH=os.pathsep.join(imports))
    check_modules(lean, env, modules, declarations, extra)


if __name__ == '__main__':
    main()

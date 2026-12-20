"""Check exact problem identity and rebuild all community dependencies from source."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
LIB = 'Conjectures/AntimagicGraphs/HighMaxDegreeYilma'
URL = 'https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/'
MOD = 'Conjectures.AntimagicGraphs.CompleteMultipartiteComplete'
TASK = '591b0a9c85b381a01e82444caa63c11012db8da0110f4a137ea2ac9c1a752eaa'
PINS = {
    'Rank': 'ecf4ec7fa8cd59d74e0f45c63db97d87ed96e5476fdefe9af21ac3386af41fe0',
    'Plan': '89389dea38232fd35cc2e202813976852d45574ce8aff2a2365ba63324dc9365',
    'Large': '884587bc10b3b1294ed761dac066542b64b5530d6f4c83c406c40c63fe98e988',
    'Check': '5c652fcac90632eb3a231c59cd07a2a395151e603defc04d3dfd1a099a7871ba',
    'Small': '49f9108cd73f34afb59e67daaff0313401846b4ecc1bd84edeede65138aee938',
    '': '3ce32148e4637301048fa5c7aaa564d4a73bdbd2953adf0cc91ea5bc8bda56dc',
}


def check(work):
    work.mkdir(parents=True, exist_ok=False)
    lean = ['lean', '--root=' + str(work)]
    os.environ['LEAN_PATH'] = str(work) + os.pathsep + os.environ['LEAN_PATH']
    for name, digest in PINS.items():
        rel = LIB + ('/' + name if name else '') + '.lean'
        file = work / rel
        file.parent.mkdir(exist_ok=True, parents=True)
        with urlopen(URL + rel, timeout=45) as response:
            data = response.read()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError('community dependency changed ' + rel)
        file.write_bytes(data)
        print('checking', rel, flush=True)
        subprocess.run([*lean, '-o', file.with_suffix('.olean'), file], check=True)
    source = (ROOT / 'CompleteMultipartiteComplete.lean').read_text(encoding='utf8')
    statement = source.split('theorem ' + MOD + ' : (')[1].split(') := by\n  intro IsAntimagic')[0]
    if hashlib.sha256(statement.encode()).hexdigest() != TASK:
        raise ValueError('different goal')
    if [x for x in source.splitlines() if x.startswith('import ')] != ['import ' + LIB.replace('/', '.')]:
        raise ValueError('unexpected dependencies')
    proof = work / 'Proof.lean'
    proof.write_text(source + '\n#print axioms ' + MOD + '\n', encoding='utf8')
    p = subprocess.run([*lean, proof], capture_output=True, text=True, encoding='utf8')
    print(p.stdout, p.stderr)
    p.check_returncode()
    expected = f"'{MOD}' depends on axioms: [propext, choice, Quot.sound]"
    if expected not in p.stdout.splitlines():
        raise ValueError('axiom check failed')
    print('verified statement', TASK)


if __name__ == '__main__':
    check(Path(sys.argv[1]).resolve())

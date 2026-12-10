"""Check the source inventory, mathematical token ledger and verification interfaces."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, self_test

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def load(path):
    return json.loads((ROOT / path).read_text())

def validate():
    self_test()
    expected = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, rel = line.split('  ', 1)
        path = ROOT / rel
        assert path.resolve().is_relative_to(ROOT) and path.is_file() and not path.is_symlink(), rel
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, rel
        expected[rel] = digest
    actual = {str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file()
              and not {'.lake', '.git', '__pycache__'}.intersection(p.relative_to(ROOT).parts)}
    assert actual == set(expected) | {'verification/files.sha256'}, actual ^ set(expected)
    assert not (ROOT / '.github').exists()
    sources = load('verification/lean-sources.json')
    assert set(sources) == {str(p.relative_to(ROOT)) for p in ROOT.rglob('*.lean')
                           if '.lake' not in p.relative_to(ROOT).parts}
    holes = []
    for rel, entry in sources.items():
        text = (ROOT / rel).read_text()
        assert token_hash(text) == entry['executable_token_sha256'], rel
        for kind, word in spans(text):
            if kind == 'identifier' and word in {'sorry', 'admit', 'axiom'}:
                holes.append((rel, word))
    assert len(holes) == 10 and all(x == ('comparators/TailComparator/Challenge.lean', 'sorry') for x in holes), holes
    public = {x['name']: x['rev'] for x in load('verification/source.json')['external_packages']}
    for manifest in [ROOT / 'lake-manifest.json', *ROOT.glob('vendor/*/lake-manifest.json')]:
        for dep in json.loads(manifest.read_text())['packages']:
            name = dep['name'].strip('«»')
            if dep['type'] == 'path':
                target = (manifest.parent / dep['dir']).resolve()
                assert target.is_relative_to(ROOT) and (target / 'lakefile.toml').is_file(), dep
            else:
                assert dep['rev'] == public[name], dep
                assert dep['url'].split('/')[3] in {'leanprover', 'leanprover-community'}, dep
    for cfg in [ROOT / 'lakefile.toml', *ROOT.glob('vendor/*/lakefile.toml')]:
        for dep in tomllib.loads(cfg.read_text()).get('require', []):
            if 'path' in dep:
                assert (cfg.parent / dep['path'] / 'lakefile.toml').is_file(), dep
            else:
                assert dep['rev'] == public[dep['name']], dep
    statements = load('verification/statements.json')['statements']
    challenge = (ROOT / 'comparators/TailComparator/Challenge.lean').read_text()
    solution = (ROOT / 'comparators/TailComparator/Solution.lean').read_text()
    for statement in statements:
        name = statement['declaration'].split('.')[-1]
        for text in (challenge, solution):
            start = re.search(r'(?m)^theorem ' + name + r'\b', text).start()
            end = text.index(':= by', start)
            assert token_hash(text[start:end].rstrip()) == statement['signature_token_sha256'], name
    for name in ['comparator.json', 'lean4lean.json']:
        cfg = load('comparators/' + name)
        assert cfg['theorem_names'] == [x['declaration'] for x in statements]
        assert set(cfg['permitted_axioms']) == AXIOMS and not cfg.get('definition_names')
        assert cfg['challenge_module'] == 'TailComparator.Challenge'
        assert cfg['solution_module'] == 'TailComparator.Solution'
    print(f'Checked {len(expected)} files, {len(sources)} Lean sources and {len(statements)} statement contracts.')

def check_axioms(path):
    text = Path(path).read_text()
    found = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    names = {name for name, _ in found}
    expected = {s['declaration'] for s in load('verification/statements.json')['statements']}
    assert expected <= names, expected - names
    for name, raw in found:
        assert {x.strip() for x in raw.split(',') if x.strip()} <= AXIOMS, (name, raw)
    assert not re.search(r'\berror:', text)
    print(f'Checked {len(found)} reported axiom closures.')

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run without Python optimization.')
    validate()
    if args.axiom_log:
        check_axioms(args.axiom_log)

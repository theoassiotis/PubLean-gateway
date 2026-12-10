"""Check the Laguerre gateway source package without compiling Lean."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import tomllib
from lean_lex import spans, token_hash, self_test

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
IGNORED = {'.lake', '.git', '__pycache__'}

def files():
    return {p.relative_to(ROOT).as_posix(): p for p in ROOT.rglob('*')
            if p.is_file() and not any(v in IGNORED for v in p.relative_to(ROOT).parts)}

def load(name):
    return json.loads((ROOT / name).read_text())

def validate():
    self_test()
    actual = files()
    expected = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT / name
        assert re.fullmatch('[0-9a-f]{64}', digest), name
        assert path.resolve().is_relative_to(ROOT) and not path.is_symlink(), name
        assert path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    assert set(actual) == set(expected) | {'verification/files.sha256'}, 'File inventory mismatch'
    assert not (ROOT / '.github').exists(), 'Unexpected automation directory'
    assert not any(p.is_symlink() for p in ROOT.rglob('*')), 'Symlink in package'
    lean = load('verification/lean-sources.json')
    assert set(lean) == {name for name in actual if name.endswith('.lean')}
    modules = {}
    roots = [(ROOT, '')]
    lock = load('lake-manifest.json')
    for entry in lock['packages']:
        if entry['type'] == 'path':
            directory = ROOT / entry['dir']
            assert directory.resolve().is_relative_to(ROOT) and directory.is_dir(), entry
            roots.append((directory, entry['name']))
    for directory, _ in roots:
        config = tomllib.loads((directory / 'lakefile.toml').read_text())
        for library in config.get('lean_lib', []):
            source_root = directory / library.get('srcDir', '.')
            libname = library['name']
            for f in source_root.rglob('*.lean'):
                rel = f.relative_to(source_root)
                module = '.'.join(rel.with_suffix('').parts)
                if module == libname or module.startswith(libname + '.'):
                    modules.setdefault(module, f)
    holes = []
    for name, info in lean.items():
        path = ROOT / name
        text = path.read_text()
        assert token_hash(text) == info['executable_token_sha256'], name
        for kind, word in spans(text):
            if kind == 'identifier' and word in {'sorry', 'admit', 'axiom'}:
                holes.append((name, word))
        # Read only the import header before the first ordinary declaration.
        header = re.split(r'(?m)^(@\[|namespace |noncomputable |(?:private )?(?:def|theorem|lemma|structure|instance) )', text)[0]
        for imported in re.findall(r'(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)', header):
            if imported.split('.')[0] in {'Mathlib', 'Lean', 'Init', 'Std', 'Lake',
                                        'Batteries', 'Aesop', 'Qq', 'ProofWidgets',
                                        'LeanSearchClient', 'Plausible', 'ImportGraph', 'Cli'}:
                continue
            assert imported in modules, (name, 'Missing module', imported)
    assert len(holes) == 13 and all(p == 'comparators/GatewayChecks/Challenge.lean' and w == 'sorry' for p,w in holes), holes
    source = load('verification/source.json')
    pins = {p['name']:p['rev'] for p in source['external_packages']}
    for manifest in [ROOT / 'lake-manifest.json', *sorted((ROOT/'vendor').rglob('lake-manifest.json'))]:
        data = json.loads(manifest.read_text())
        for entry in data['packages']:
            if entry['type'] == 'git':
                assert entry['name'] in pins and entry['rev'] == pins[entry['name']], (manifest, entry)
                assert entry['url'].split('/')[3] in {'leanprover', 'leanprover-community'}, entry
            else:
                assert entry['type'] == 'path', entry
                target = (manifest.parent / entry['dir']).resolve()
                assert target.is_relative_to(ROOT) and target.is_dir(), (manifest, entry)
    for config in [ROOT/'lakefile.toml', *sorted((ROOT/'vendor').rglob('lakefile.toml'))]:
        table = tomllib.loads(config.read_text())
        for req in table.get('require', []):
            if 'path' in req:
                target = (config.parent / req['path']).resolve()
                assert target.is_relative_to(ROOT) and target.is_dir(), (config, req)
            else:
                assert req['name'] in pins and req['rev'] == pins[req['name']], (config,req)
    ledger = load('verification/statements.json')['statements']
    names = {row['declaration'] for row in ledger}
    assert len(names) == 13
    challenge = (ROOT/'comparators/GatewayChecks/Challenge.lean').read_text()
    solution = (ROOT/'comparators/GatewayChecks/Solution.lean').read_text()
    for filename in ['comparator.json', 'comparator-nanoda.json']:
        cfg = load('comparators/' + filename)
        assert set(cfg['theorem_names']) == names
        assert set(cfg['permitted_axioms']) == ALLOWED
        assert cfg['challenge_module'] == 'GatewayChecks.Challenge'
        assert cfg['solution_module'] == 'GatewayChecks.Solution'
    for row in ledger:
        short = row['declaration'].split('.')[-1]
        for text in (challenge, solution):
            start = re.search(r'(?m)^theorem '+re.escape(short)+r'\b', text).start()
            finish = text.index(':=', start)
            assert token_hash(text[start:finish].rstrip()) == row['signature_token_sha256'], short
    for name,path in actual.items():
        if path.suffix != '.md':
            continue
        for link in re.findall(r'\]\(([^)]+)\)', path.read_text()):
            if '://' in link or link.startswith('#'):
                continue
            target = (path.parent / link.split('#')[0]).resolve()
            assert target.is_relative_to(ROOT) and target.exists(), (name, link)
    print(f'PASS file inventory and hashes ({len(actual)} files)')
    print(f'PASS Lean lexical contracts and import availability ({len(lean)} files)')
    print('PASS 13 challenge/solution signatures and isolated placeholders')
    print('PASS public dependency pins, local path closure and documentation links')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    validate()

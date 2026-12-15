"""Count one disabled Verum test per declaration, as in the CLI."""
import argparse
from bisect import bisect_right
import json
from pathlib import Path
import re

from intrinsic_declarations import tokens

IGNORE = {'ignore', 'ignored'}
TEST = {'test', 'test_case', 'property'}
OWNER = re.compile(r'\bT[0-9]{4,}\b')
BASELINE = Path('scripts/ci/ignored_tests_without_a_task.txt')


def ignored_tests(source):
    """Yield (line, name, references) for top-level disabled test functions."""
    if 'ignore' not in source:
        return
    # The shared Verum lexer skips comments and literal contents. Keep
    # their original offsets to inspect only this header's comments and
    # the ignore reason. Never search inside another attribute's arguments.
    code = list(tokens(source))
    newlines = [m.start() for m in re.finditer('\n', source)]
    attrs, evidence = {}, []
    i = braces = 0
    end = None
    while i < len(code):
        start, word = code[i]
        i += 1
        if word in ('{', '}', ';'):
            braces += (word == '{') - (word == '}')
            attrs.clear()
            evidence.clear()
            end = None
        if braces or word not in ('@', 'fn') or i == len(code):
            continue

        if word == 'fn' and not attrs:
            continue
        if end is None:
            # Leave trailing comments with the preceding declaration.
            end = 0
            if i > 1:
                end = source.find('\n', code[i - 2][0], start) + 1 or start
            for blank in re.compile(r'\n[ \t]*\n').finditer(source, end, start):
                end = blank.end()
        evidence.extend(OWNER.finditer(source, end, start))
        if word == 'fn':
            if attrs.keys() & TEST and attrs.keys() & IGNORE:
                pos = min(attrs[a] for a in IGNORE if a in attrs)
                site = bisect_right(newlines, pos)
                refs = {m[0] for m in evidence
                        if abs(bisect_right(newlines, m.start()) - site) <= 10}
                yield site + 1, code[i][1], refs
            attrs.clear()
            evidence.clear()
            end = None
            continue

        name_pos, name = code[i]
        i += 1
        attrs[name] = start
        end = name_pos + len(name)
        if i < len(code) and code[i][1] == '(':
            depth = 1
            i += 1
            while depth:
                if i == len(code):
                    raise ValueError(f'unclosed attribute @{name}')
                pos, part = code[i]
                i += 1
                depth += (part == '(') - (part == ')')
            end = pos + 1
        if name in IGNORE:
            evidence.extend(OWNER.finditer(source, start, end))


def audit(sources, baseline, active_tasks=None):
    # Even a line that still matches can now belong to a different test.
    # Never subtract locations from the list, or allow orphaned exceptions.
    old = [s for s in baseline.splitlines() if s.strip() and not s.lstrip().startswith('#')]
    missing, inactive = [], []
    ignored = files = 0
    for path, text in sources:
        files += 1
        try:
            for line, name, refs in ignored_tests(text):
                ignored += 1
                if not refs:
                    missing.append(dict(file=str(path), line=line, name=name))
                elif active_tasks is not None and refs.isdisjoint(active_tasks):
                    inactive.append(dict(file=str(path), line=line, name=name, tasks=sorted(refs)))
        except ValueError as error:
            raise ValueError(f'{path}: {error}') from error
    ok = bool(files) and not missing and not inactive and not old
    result = dict(ok=ok, files=files, ignored=ignored, missing=missing, obsolete_baseline=old)
    if active_tasks is not None:
        result['inactive'] = inactive
    return result


def selftest():
    bare = '@ignore\n@test\nfn deferred() {}\n'
    live = '// T0620\n// waiting for the fix\n' + bare
    prose = ('// @ignore\n/* @ignored /* @test */ fn fake() {} */\n'
             'const S = """\n@ignore\n@test fn fake() {}\n""";\n'
             'const U = "https://example.org/\\"@ignore\\"";\n'
             '@ignored_example @test fn active() {}\n')
    checks = [
        (prose, 0, []),
        (bare, 1, ['deferred']),
        (live, 1, []),
        (live + bare, 2, ['deferred']),
        ('@ignore("T0620") @test fn previous() {} ' + bare, 2, ['deferred']),
        ('@ignore @test fn first() {} @ignored("T0620") @test fn next() {}', 2, ['first']),
        ('@test @ignore("reason // only") fn trial() { let s = "T0620"; }', 1, ['trial']),
        ('@test @ignored("T0620") async fn named() {}', 1, []),
        ('@ignored @property fn law() {}', 1, ['law']),
        ('@test_case(1) @ignored // T0620\nfn row() {}', 1, []),
        ('@test @ignored("A64") fn debt() {}', 1, ['debt']),
        ('@test @ignore("A139") fn absent() {}', 1, ['absent']),
        ('@test fn before() { /* T0620 */ } // T0620\n' + bare, 1, ['deferred']),
        (bare + '// T0620\n@test fn next() {}', 1, ['deferred']),
        ('@tag("T0620") ' + bare, 1, ['deferred']),
        ('// T0620\n\n' + bare, 1, ['deferred']),
        ('// T0620\n' + '// old\n' * 10 + bare, 1, ['deferred']),
    ]
    for text, count, missing in checks:
        result = audit([('sample.vr', text)], '')
        if (result['ignored'] != count or result['ok'] != (not missing)
                or [m['name'] for m in result['missing']] != missing):
            raise SystemExit(f'wrong attribution in {text!r}: {result}')
    for text in (bare, live, prose):
        if audit([('sample.vr', text)], 'sample.vr:1')['ok']:
            raise SystemExit('accepted an obsolete location exception')
    if audit([], '')['ok']:
        raise SystemExit('accepted an empty source tree')
    linked = [('sample.vr', live)]
    if not audit(linked, '', {'T0620'})['ok'] or audit(linked, '', {'T0621'})['ok']:
        raise SystemExit('failed to distinguish a live owner from a stale task')
    if not audit([('sample.vr', '// T0621\n' + live)], '', {'T0620'})['ok']:
        raise SystemExit('failed to accept a live task alongside historical evidence')
    try:
        audit([('sample.vr', '@ignore(')], '')
    except ValueError as error:
        assert 'sample.vr' in str(error)
    else:
        raise SystemExit('accepted an unclosed attribute')
    print('check-ignored-tests: selftest passed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--selftest', action='store_true')
    mode.add_argument('--json', action='store_true')
    parser.add_argument('--task-pool', type=Path, metavar='PATH',
                        help='require a local open or claimed task for each ignored test')
    args = parser.parse_args()
    if args.selftest:
        return selftest()
    active_tasks = None
    if args.task_pool is not None:
        active_tasks = set()
        for state in ('open', 'claimed'):
            directory = args.task_pool / state
            if not directory.is_dir():
                parser.error(f'missing task directory {directory}')
            active_tasks.update(p.stem for p in directory.glob('T*.md')
                                if p.is_file() and OWNER.fullmatch(p.stem))
    files = sorted(Path('core-tests').rglob('*.vr'))
    report = audit(((p, p.read_text(encoding='utf-8')) for p in files),
                   BASELINE.read_text(encoding='utf-8') if BASELINE.exists() else '', active_tasks)
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(f"check-ignored-tests: {report['files']} files, {report['ignored']} ignored, "
              f"{len(report['missing'])} without a task")
        for item in report['missing']:
            print('{file}:{line}: {name} needs T#### on the test'.format(**item))
        for item in report.get('inactive', []):
            print('{file}:{line}: {name} has no open or claimed task among {tasks}'.format(**item))
        if report['obsolete_baseline']:
            print(f"Remove {BASELINE} ({len(report['obsolete_baseline'])} obsolete entries).")
    return int(not report['ok'])


if __name__ == '__main__':
    raise SystemExit(main())

"""The coverage table in README.md. It counts what is covered and cannot tell whether a statement is the right one."""

import re

START, END = '<!-- coverage: printed by ./dev coverage -->\n', '<!-- end of coverage -->'
UNFINISHED = re.compile(r'\*\*Status: (?!accepted)')  # a record starts with "**Status: open.**"


def instructions(root):
    """The rows of K0.12's instruction table: the loads, which have an execution proof, and the others."""
    text = (root / 'proof/k12/Table.v').read_text(encoding='utf-8')
    return [len(re.findall(r'^  \("', re.search(rf'^Definition {name} := \[\n(.*?)\]\.$', text, re.M | re.S)[1], re.M))
            for name in ('loads', 'others')]


def kernel_code(root, done):
    """The instructions in kernel/README.md: those with one name of a theorem, if their step is finished, and all."""
    text = (root / 'kernel/README.md').read_text(encoding='utf-8')
    rows = re.findall(r'^\| (K\d\.\d+) \| .* \| (.*) \|$', text, re.M)
    return sum(step in done and bool(re.fullmatch(r'`\w+`', theorem)) for step, theorem in rows), len(rows)


def target_checks(root):
    text = (root / 'docs/k02-profile.md').read_text(encoding='utf-8')
    section = re.search(r'^## Target qualification checklist\n(.*?)(?=^## |\Z)', text, re.M | re.S)[1]
    if '**All rows open.' not in section:
        raise ValueError('a target check was closed, so dev_coverage.py has to count the closed ones')
    return len(re.findall(r'^\| (?!---|Rule or choice)', section, re.M))


def table(root, steps, gates, final):
    records = {key: root / f'evidence/{key}.md' for key in steps}
    done = {key for key, path in records.items()
            if path.is_file() and not UNFINISHED.search(path.read_text(encoding='utf-8'))}
    loads, others = instructions(root)
    proved = loads if 'K0.12' in done else 0
    covered, linked = kernel_code(root, done)
    if final in done:
        raise ValueError(f'{final} is finished, so dev_coverage.py has to count the accepted M5 criteria')
    rows = [('Roadmap steps accepted', f'{len(done)} of {len(steps)}'),
            ('Enabled instructions proved for any operands', f'{proved} of {loads + others}, the loads'),
            ('Kernel code covered by a theorem', f'{covered} of {linked} linked instructions'),
            ('Checks on the target machine', f'0 of {target_checks(root)}'),
            ('M5 criteria', f'0 of {len(gates)}')]  # open until the final review
    return '| Measure | Covered |\n| --- | --- |\n' + ''.join(f'| {name} | {value} |\n' for name, value in rows)


def published(root):
    text = (root / 'README.md').read_text(encoding='utf-8')
    return text[text.index(START) + len(START):text.index(END)]

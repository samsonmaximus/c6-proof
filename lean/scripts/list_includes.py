#!/usr/bin/env python3
"""list_includes.py [--summary] [--missing] [--check PREFIX ...] [--closure MODULE ...]   (lane L-REBUILD)

The files that the Lean sources of lean/ read at elaboration time (`include_str "…"` and
`include_latin1 "…"`, resolved relative to the including file, as Lean does), and whether they exist.
Lake does not track these files, so a build from a fresh clone needs all of them in place first; the
ones under lean/.lake/ are generated proof files (not in git), see lean/REBUILD.md.

  --summary            counts per directory (needed / missing)
  --missing            the missing files, one per line, with the first module that includes it
  --check PREFIX ...   exit 1 if a file under lean/PREFIX (e.g. .lake/rd) is missing
  --closure MODULE ... restrict to the modules in the import closure of the given modules
                       (e.g. Erdos811.Census.Batch); combine with --missing or --check ''
"""
import os, re, sys, collections

L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))   # lean/
PAT = re.compile(r'(?<![`"])include_(?:str|latin1)[ \t]+"([^"\n]+)"')
IMP = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)', re.M)


def module_file(m):
    p = os.path.join(L, *m.split('.')) + '.lean'
    return p if os.path.exists(p) else None


def closure(mods):
    seen, todo = set(), list(mods)
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        p = module_file(m)
        if p is None:
            continue          # Mathlib, Lean core: no include files of ours
        seen.add(m)
        todo.extend(IMP.findall(open(p, encoding='utf-8').read()))
    return seen


def includes(files=None):
    need = {}
    if files is None:
        files = []
        for root, ds, fs in os.walk(L):
            ds[:] = [d for d in ds if d != '.lake']
            files += [os.path.join(root, f) for f in fs if f.endswith('.lean')]
    for p in files:
        for m in PAT.finditer(open(p, encoding='utf-8').read()):
            t = os.path.normpath(os.path.join(os.path.dirname(p), m.group(1)))
            need.setdefault(t, []).append(os.path.relpath(p, L))
    return need


if __name__ == '__main__':
    a = sys.argv[1:]

    def opt(name):
        if name not in a:
            return None
        i = a.index(name); j = i + 1
        while j < len(a) and not a[j].startswith('--'):
            j += 1
        return a[i + 1:j]
    cl = opt('--closure')
    need = includes([module_file(m) for m in sorted(closure(cl))] if cl else None)
    rel = lambda t: os.path.relpath(t, os.path.dirname(L))
    cnt = collections.Counter(); miss = collections.Counter(); bad = 0
    chk = opt('--check')
    for t in sorted(need):
        k = '/'.join(rel(t).split('/')[:3])
        cnt[k] += 1
        if not os.path.exists(t):
            miss[k] += 1
            if '--missing' in a:
                print(rel(t), '<-', need[t][0])
            if chk is not None and any(os.path.relpath(t, L).startswith(pre) for pre in (chk or [''])):
                bad += 1
    if '--summary' in a:
        for k in sorted(cnt):
            print('%6d needed %6d missing  %s' % (cnt[k], miss[k], k))
    print('include files: %d needed, %d missing%s' % (len(need), sum(miss.values()),
          '' if chk is None else '; %d missing under %s' % (bad, ' '.join(chk) or 'lean/')))
    sys.exit(1 if bad else 0)

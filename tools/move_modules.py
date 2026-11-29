#!/usr/bin/env python3
"""Move Lattice-Probability modules by a table, rewrite imports, and record the moves in MIGRATION.md.

Run from the repository root of a Lattice-Probability checkout (or of a dependent for `dependent`).

  move_modules.py check TABLE [--moves OUT.tsv]
                                         expand the table and check it; changes nothing. With --moves, write the
                                         per-file moves (`old path<TAB>new path`, sorted by old path) to OUT.tsv, the
                                         input of rewrite_module_comments.py
  move_modules.py apply TABLE [--note TEXT]
                                         git mv, rewrite imports (LatticeProb/, LatticeProb.lean, LatticeProbAudit/,
                                         every other tracked .lean), lakefile.lean module names, NOTICE paths, exact
                                         file paths in yaml/json/cff/toml records, and add the moves to MIGRATION.md
                                         (its sections after the module list, from the first `## ` heading on, are
                                         kept as they are); prints what else mentions a moved path
  move_modules.py umbrellas [--exclude TOP ...] [--force]
                                         write LatticeProb/<Top>.lean importing every module of LatticeProb/<Top>/
                                         and make LatticeProb.lean import the umbrellas and the remaining top-level
                                         modules (excluded folders are not imported by the root). A file that already
                                         carries the generated mark is rewritten with the text below its generated
                                         docstring kept; a hand-written file is replaced only with --force, keeping its
                                         comments below the new docstring
  move_modules.py dependent MIGRATION.md [DIR]
                                         in a dependent checkout: rewrite its `import LatticeProb.*` lines from the
                                         old -> new module map of MIGRATION.md (all .lean files under DIR, default .)

TABLE: tab-separated lines `old<TAB>new`, paths relative to the root, each a folder or a single tracked file
(any file type); blank lines and lines starting with '#' are ignored; extra columns are ignored. A row for a file
or a deeper folder wins over a row for a folder containing it. Names and namespaces are never changed: only files
move, and only import lines, lakefile module names and NOTICE paths are edited.
"""
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict

ROOT_LIB = "LatticeProb"
MIGRATION = "MIGRATION.md"


def git(*args, capture=True):
    r = subprocess.run(["git", *args], capture_output=capture, text=True)
    if r.returncode != 0:
        sys.exit(f"git {' '.join(args)} failed:\n{r.stderr}")
    return r.stdout


def tracked():
    return [f for f in git("ls-files").splitlines() if f]


def read_table(path):
    rows = []
    for ln, line in enumerate(open(path, encoding="utf-8"), 1):
        s = line.rstrip("\n")
        if not s.strip() or s.lstrip().startswith("#"):
            continue
        parts = s.split("\t")
        if len(parts) < 2 or not parts[0].strip() or not parts[1].strip():
            sys.exit(f"{path}:{ln}: expected old<TAB>new")
        rows.append((parts[0].strip().rstrip("/"), parts[1].strip().rstrip("/"), ln))
    return rows


def module_of(path):
    return path[:-5].replace("/", ".") if path.endswith(".lean") else None


def expand(rows, files):
    """File-level moves {old: new}; the most specific row wins; returns (moves, errors, warnings)."""
    fileset = set(files)
    moves, owner, errors, warnings = {}, {}, [], []
    # most specific first: files, then folders by depth (deeper first)
    order = sorted(rows, key=lambda r: (r[0] not in fileset, -r[0].count("/")))
    for old, new, ln in order:
        if old in fileset:
            if old in moves:
                errors.append(f"row {ln}: {old} already moved by row {owner[old]}")
                continue
            moves[old], owner[old] = new, ln
            continue
        pref = old + "/"
        sub = [f for f in files if f.startswith(pref)]
        if not sub:
            errors.append(f"row {ln}: no tracked file at or under {old}")
            continue
        for f in sub:
            if f in moves:
                if owner[f] == ln:
                    errors.append(f"row {ln}: {f} twice")
                continue  # a more specific row already placed it
            moves[f], owner[f] = new + "/" + f[len(pref):], ln
        umb = old + ".lean"
        if umb in fileset and umb not in [r[0] for r in rows]:
            warnings.append(f"row {ln}: folder {old} moves but its sibling module {umb} has no row")
    return moves, owner, errors, warnings


def check(rows, files):
    moves, owner, errors, warnings = expand(rows, files)
    fileset = set(files)
    staying = fileset - set(moves)
    tgt = Counter(moves.values())
    for t, c in tgt.items():
        if c > 1:
            srcs = sorted(s for s, n in moves.items() if n == t)
            errors.append(f"target {t} receives {c} files: {', '.join(srcs)}")
    for s, t in moves.items():
        if t in staying:
            errors.append(f"target {t} (from {s}) is an existing file that does not move")
    lower_staying = defaultdict(list)
    for f in staying:
        lower_staying[f.lower()].append(f)
    for s, t in moves.items():
        if t.lower() in lower_staying and t not in staying:
            warnings.append(f"target {t} differs only in case from {lower_staying[t.lower()]}")
        if not t.startswith(ROOT_LIB + "/") and s.endswith(".lean") and s.startswith(ROOT_LIB + "/"):
            errors.append(f"module {s} would leave {ROOT_LIB}/ ({t})")
    # same basename landing in one folder
    by_dir = defaultdict(list)
    for f in list(staying) + list(moves.values()):
        by_dir[os.path.dirname(f)].append(os.path.basename(f).lower())
    for d, names in by_dir.items():
        for n, c in Counter(names).items():
            if c > 1:
                errors.append(f"folder {d} would hold {c} files named {n} (case-insensitive)")
    modmap = {module_of(s): module_of(t) for s, t in moves.items() if s.endswith(".lean")}
    return moves, owner, modmap, errors, warnings


HEADER_KW = re.compile(r"^\s*(module|prelude)\b")
IMPORT_RE = re.compile(r"^(\s*(?:(?:public|private|meta)\s+)*import\s+)([^\s]+)(.*)$")


def rewrite_header_imports(text, modmap):
    """Rewrite import lines of the header only (before the first command), skipping comments.

    A line may close a block comment and continue with code (`-/import Mathlib`): the code that follows the comment
    is read like a line of its own, and the rest of the line is kept byte-identical."""
    out, changed, depth, in_header = [], 0, 0, True
    for line in text.split("\n"):
        if in_header:
            i, start = 0, None  # start: index of the first code character outside comments
            while i < len(line):
                if depth == 0 and line.startswith("--", i):
                    break
                if line.startswith("/-", i):
                    depth += 1
                    i += 2
                    continue
                if depth > 0 and line.startswith("-/", i):
                    depth -= 1
                    i += 2
                    continue
                if depth == 0 and start is None and not line[i].isspace():
                    start = i
                i += 1
            if start is not None:
                code = line[start:]
                m = IMPORT_RE.match(code)
                if m:
                    mod = m.group(2)
                    if mod in modmap:
                        line = line[:start] + m.group(1).lstrip() + modmap[mod] + m.group(3)
                        changed += 1
                elif not HEADER_KW.match(code):
                    in_header = False
        out.append(line)
    return "\n".join(out), changed


def lean_files(base="."):
    for d, dirs, fs in os.walk(base):
        dirs[:] = [x for x in dirs if x not in (".lake", "lake-packages", ".git", "build")]
        for f in fs:
            if f.endswith(".lean"):
                yield os.path.normpath(os.path.join(d, f))


def update_migration(modmap, note):
    old = {}
    header = (
        "# Module path migration\n\n"
        "Lattice-Probability moved modules between folders. Declaration names and namespaces did not change; only\n"
        "module paths did. A dependent that bumps its pin rewrites its imports, from its own checkout, with\n"
        "`python3 .lake/packages/lattice-probability/tools/move_modules.py dependent "
        ".lake/packages/lattice-probability/MIGRATION.md`\n"
        "(or by hand from the list below). Each line is `old module -> new module`, sorted by the old module.\n"
    )
    notes, tail = [], []
    if os.path.exists(MIGRATION):
        for line in open(MIGRATION, encoding="utf-8"):
            # the sections after the list of module moves (from the first `## ` heading on) are kept as they are
            if tail or line.startswith("## "):
                tail.append(line)
                continue
            m = re.match(r"^- `([^`]+)` -> `([^`]+)`\s*$", line)
            if m:
                old[m.group(1)] = m.group(2)
            elif line.startswith("Stage note: "):
                notes.append(line.rstrip("\n"))
    # chain earlier moves through the new ones
    for k, v in list(old.items()):
        if v in modmap:
            old[k] = modmap[v]
    for k, v in modmap.items():
        old[k] = v
    if note:
        notes.append("Stage note: " + note)
    with open(MIGRATION, "w", encoding="utf-8") as fh:
        fh.write(header + "\n")
        for n in notes:
            fh.write(n + "\n")
        if notes:
            fh.write("\n")
        for k in sorted(old):
            fh.write(f"- `{k}` -> `{old[k]}`\n")
        if tail:
            fh.write("\n")
            fh.writelines(tail)
    named = sorted({t for line in tail for t in re.findall(r"`([^`]+)`", line) if t in modmap})
    if named:
        print(f"{MIGRATION}: the sections after the module list name {len(named)} moved modules; "
              f"update them by hand: {', '.join(named[:10])}{' ...' if len(named) > 10 else ''}")


def path_forms(p):
    forms = {p}
    if p.startswith(ROOT_LIB + "/"):
        forms.add(p[len(ROOT_LIB) + 1:])
    return forms


def rewrite_notice(moves, rows, modmap):
    if not os.path.exists("NOTICE"):
        return []
    text = open("NOTICE", encoding="utf-8").read()
    pairs = []
    for old, new, _ in rows:
        for fo in path_forms(old):
            nn = new if fo == old else new[len(ROOT_LIB) + 1:] if new.startswith(ROOT_LIB + "/") else new
            pairs.append((fo, nn))
    for o, n in modmap.items():
        pairs.append((o, n))
    pairs.sort(key=lambda x: -len(x[0]))
    changes = []
    for o, n in pairs:
        # a bare word (no '/' and no '.') is replaced only where it is used as a path, i.e. followed by '/'
        tail = r"(?=/)" if ("/" not in o and "." not in o) else r"(?=[/.\s,;:)\]`'\"]|$)"
        pat = re.compile(r"(?<![A-Za-z0-9_./])" + re.escape(o) + tail)
        new_text, k = pat.subn(n, text)
        if k:
            changes.append(f"NOTICE: {o} -> {n} ({k}x)")
            text = new_text
    open("NOTICE", "w", encoding="utf-8").write(text)
    return changes


RECORD_SUFFIXES = (".yaml", ".yml", ".json", ".cff", ".toml")


def rewrite_records(moves, modmap=None):
    """In machine-readable records (yaml, json, cff, toml): exact full paths of moved files, and moved module names on
    lines whose key is `module` (declaration names may coincide with module names, so other keys are left alone)."""
    changes = []
    if not moves:
        return changes
    modmap = modmap or {}
    modpat = (re.compile(r"(?<![A-Za-z0-9_.'])(" + "|".join(re.escape(s) for s in sorted(modmap, key=len, reverse=True))
                         + r")(?![A-Za-z0-9_.'])") if modmap else None)
    keyline = re.compile(r'^\s*(?:-\s*)?"?module"?\s*:')
    pat = re.compile(r"(?<![A-Za-z0-9_./])(" + "|".join(re.escape(s) for s in sorted(moves, key=len, reverse=True))
                     + r")(?![A-Za-z0-9_/])")
    for f in tracked():
        if not f.endswith(RECORD_SUFFIXES) or not os.path.isfile(f):
            continue
        try:
            text = open(f, encoding="utf-8").read()
        except (UnicodeDecodeError, OSError):
            continue
        new, k = pat.subn(lambda m: moves[m.group(1)], text)
        km = 0
        if modpat:
            lines = new.split("\n")
            for i, line in enumerate(lines):
                if keyline.match(line):
                    lines[i], c = modpat.subn(lambda m: modmap[m.group(1)], line)
                    km += c
            new = "\n".join(lines)
        if k or km:
            open(f, "w", encoding="utf-8").write(new)
            changes.append(f"record {f}: {k} file paths, {km} module names")
    return changes


def rewrite_lakefile(modmap, rows):
    if not os.path.exists("lakefile.lean"):
        return []
    text = open("lakefile.lean", encoding="utf-8").read()
    folder = {}
    for old, new, _ in rows:
        if not old.endswith(".lean"):
            folder[old.replace("/", ".")] = new.replace("/", ".")
    changes = []

    def sub(m):
        name = m.group(1)
        if name in modmap:
            changes.append(f"lakefile: {name} -> {modmap[name]}")
            return "`" + modmap[name]
        if name in folder:
            changes.append(f"lakefile: {name} -> {folder[name]}")
            return "`" + folder[name]
        return m.group(0)

    text = re.sub(r"`(" + ROOT_LIB + r"(?:\.[A-Za-z0-9_]+)+)", sub, text)
    open("lakefile.lean", "w", encoding="utf-8").write(text)
    return changes


def report_mentions(moves, rows, modmap):
    """Tracked non-Lean files, and Lean comments, still mentioning a moved path or module."""
    keys = set(modmap) | {o for o, _, _ in rows}
    keys |= {k[len(ROOT_LIB) + 1:] for k in list(keys) if k.startswith(ROOT_LIB + "/")}
    keys = {k for k in keys if ("/" in k or "." in k) and len(k) > 6}
    pat = re.compile("|".join(re.escape(k) for k in sorted(keys, key=len, reverse=True))) if keys else None
    hits = Counter()
    for f in tracked():
        if f.endswith(".lean") or f == "NOTICE" or f == MIGRATION or not pat:
            continue
        try:
            t = open(f, encoding="utf-8").read()
        except (UnicodeDecodeError, OSError):
            continue
        n = len(pat.findall(t))
        if n:
            hits[f] = n
    return hits


def cmd_check(table, moves_out=None):
    rows = read_table(table)
    moves, owner, modmap, errors, warnings = check(rows, tracked())
    if moves_out:
        with open(moves_out, "w", encoding="utf-8") as fh:
            for s_, t_ in sorted(moves.items()):
                fh.write(f"{s_}\t{t_}\n")
    nlean = sum(1 for s in moves if s.endswith(".lean"))
    print(f"rows {len(rows)}; files moved {len(moves)} ({nlean} .lean, {len(moves) - nlean} other); "
          f"modules renamed {len(modmap)}")
    for w in warnings:
        print("WARNING", w)
    for e in errors:
        print("ERROR", e)
    return moves, owner, modmap, rows, errors


def cmd_apply(table, note):
    if git("status", "--porcelain", "--untracked-files=no").strip():
        sys.exit("the work tree has uncommitted changes to tracked files; commit or stash them first")
    moves, owner, modmap, rows, errors = cmd_check(table)
    if errors:
        sys.exit(f"{len(errors)} errors: nothing moved")
    for s, t in sorted(moves.items()):
        os.makedirs(os.path.dirname(t) or ".", exist_ok=True)
        git("mv", s, t)
    for s in moves:  # remove emptied folders
        d = os.path.dirname(s)
        while d and os.path.isdir(d) and not os.listdir(d):
            os.rmdir(d)
            d = os.path.dirname(d)
    nfiles = nlines = 0
    for f in lean_files("."):
        txt = open(f, encoding="utf-8").read()
        new, k = rewrite_header_imports(txt, modmap)
        if k:
            open(f, "w", encoding="utf-8").write(new)
            nfiles += 1
            nlines += k
    print(f"imports rewritten: {nlines} lines in {nfiles} files")
    for c in rewrite_lakefile(modmap, rows):
        print(c)
    for c in rewrite_notice(moves, rows, modmap):
        print(c)
    for c in rewrite_records(moves, modmap):
        print(c)
    update_migration(modmap, note)
    print(f"{MIGRATION}: {len(modmap)} modules added")
    hits = report_mentions(moves, rows, modmap)
    if hits:
        print("Other tracked files mentioning a moved path or module (not edited):")
        for f, n in hits.most_common():
            print(f"  {f}: {n}")


GEN_MARK = "Generated by tools/move_modules.py umbrellas"


def cmd_umbrellas(exclude, force):
    lib = ROOT_LIB
    tops = sorted(d for d in os.listdir(lib) if os.path.isdir(os.path.join(lib, d)))
    umbrella_mods, written = [], []
    for d in tops:
        mods = sorted(module_of(f) for f in lean_files(os.path.join(lib, d)))
        if not mods:
            continue
        path = os.path.join(lib, d + ".lean")
        kept = ""
        if os.path.exists(path):
            old_text = open(path, encoding="utf-8").read()
            if GEN_MARK not in old_text and not force:
                print(f"SKIP {path}: exists and was not generated (use --force to replace it)")
                if d not in exclude:
                    umbrella_mods.append(f"{lib}.{d}")
                continue
            if GEN_MARK not in old_text:
                # keep the comments of a hand-written file (for example a credit sentence) below the new docstring
                kept = "\n".join(l for l in old_text.split("\n") if not IMPORT_RE.match(l)).strip()
            else:
                # a generated file: keep everything after the generated docstring block, so that a rerun changes nothing
                at = old_text.index(GEN_MARK)
                close = old_text.find("-/", at)
                kept = old_text[close + 2:].strip() if close >= 0 and old_text.rfind("/-!", 0, at) >= 0 else ""
        with open(path, "w", encoding="utf-8") as fh:
            for m in mods:
                fh.write(f"import {m}\n")
            fh.write(f"\n/-!\n# `{lib}.{d}`\n\nImports every module of `{lib}/{d}/`. {GEN_MARK}.\n-/\n")
            if kept:
                fh.write("\n" + kept + "\n")
        written.append(path)
        if d not in exclude:
            umbrella_mods.append(f"{lib}.{d}")
    loose = sorted(module_of(os.path.join(lib, f)) for f in os.listdir(lib)
                   if f.endswith(".lean") and not os.path.isdir(os.path.join(lib, f[:-5])))
    root = sorted(set(umbrella_mods) | set(loose))
    with open(lib + ".lean", "w", encoding="utf-8") as fh:
        for m in root:
            fh.write(f"import {m}\n")
        fh.write(f"\n/-!\n# `{lib}`\n\nThe root of the library: it imports the umbrella module of every top folder "
                 f"(each importing every module of its folder) and the remaining top-level modules. {GEN_MARK}.\n-/\n")
    print(f"umbrellas written: {len(written)}; root imports {len(root)} modules "
          f"({len(umbrella_mods)} umbrellas, {len(loose)} top-level modules); excluded: {', '.join(exclude) or '-'}")


def cmd_dependent(mig, base):
    modmap = {}
    for line in open(mig, encoding="utf-8"):
        m = re.match(r"^- `([^`]+)` -> `([^`]+)`\s*$", line)
        if m:
            modmap[m.group(1)] = m.group(2)
    nfiles = nlines = 0
    for f in lean_files(base):
        txt = open(f, encoding="utf-8").read()
        new, k = rewrite_header_imports(txt, modmap)
        if k:
            open(f, "w", encoding="utf-8").write(new)
            nfiles += 1
            nlines += k
    print(f"{len(modmap)} module moves read; imports rewritten: {nlines} lines in {nfiles} files under {base}")


def main(argv):
    if len(argv) < 2:
        sys.exit(__doc__)
    cmd = argv[1]
    if cmd == "check" and len(argv) in (3, 5) and (len(argv) == 3 or argv[3] == "--moves"):
        _, _, _, _, errors = cmd_check(argv[2], argv[4] if len(argv) == 5 else None)
        sys.exit(1 if errors else 0)
    if cmd == "apply" and len(argv) >= 3:
        note = argv[argv.index("--note") + 1] if "--note" in argv else ""
        cmd_apply(argv[2], note)
        return
    if cmd == "umbrellas":
        ex = [a for i, a in enumerate(argv[2:], 2) if argv[i - 1] == "--exclude"]
        cmd_umbrellas(ex, "--force" in argv)
        return
    if cmd == "dependent" and len(argv) >= 3:
        cmd_dependent(argv[2], argv[3] if len(argv) > 3 else ".")
        return
    sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv)

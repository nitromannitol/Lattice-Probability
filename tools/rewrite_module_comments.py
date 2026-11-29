#!/usr/bin/env python3
"""Rewrite the module names and file paths that Lean comments and docstrings cite after modules have moved.

Only comments and docstrings are edited: every exact old module name and every exact old file path of the moves is
replaced by the new one. A module name that is also the name of a declaration or namespace of the tree is skipped,
because such a mention stays true after the move. Code (outside comments) is never touched. Names wrapped over a
line break and mentions of a moved folder are reported and left for a hand edit.

The comparator challenges that tools/check_axioms.py pins by sha256 (LatticeProbAudit/<Pair>/Challenge.lean for every
pair in its CHALLENGE_SHA256) are never edited: the names and paths that `plan` and `apply` would have replaced in them
are counted and listed as "frozen". The list is read from tools/check_axioms.py; if that file cannot be imported, every
LatticeProbAudit/*/Challenge.lean is treated as frozen.

Run from the repository root, before or after `tools/move_modules.py apply` (the rewrite depends on file contents only).

  rewrite_module_comments.py plan MOVES.tsv [OUT.tsv]   list what would change (and what is left for a hand edit);
                                                        changes nothing
  rewrite_module_comments.py apply MOVES.tsv            make the changes

MOVES.tsv: per-file lines `old path<TAB>new path`, as written by `tools/move_modules.py check TABLE --moves MOVES.tsv`.
"""
import os
import re
import subprocess
import sys
from collections import Counter

LIB = "LatticeProb"


def frozen_files():
    """Files whose content is pinned by sha256 in tools/check_axioms.py (never edited here)."""
    here = os.path.dirname(os.path.abspath(__file__))
    try:
        sys.path.insert(0, here)
        from check_axioms import CHALLENGE_SHA256
        return {f"LatticeProbAudit/{pair}/Challenge.lean" for pair in CHALLENGE_SHA256}
    except Exception:
        return None
    finally:
        if sys.path and sys.path[0] == here:
            sys.path.pop(0)


FROZEN = frozen_files()


def is_frozen(f):
    if FROZEN is not None:
        return f in FROZEN
    return re.fullmatch(r"LatticeProbAudit/[^/]+/Challenge\.lean", f) is not None
IDENT = r"[A-Za-z_][A-Za-z0-9_']*"
DOTTED = re.compile(r"(?<![A-Za-z0-9_.'])(" + IDENT + r"(?:\." + IDENT + r")+)")
PATH = re.compile(r"(?<![A-Za-z0-9_./-])((?:[A-Za-z0-9_-]+/)+[A-Za-z0-9_-]+\.lean)(?![A-Za-z0-9_])")
DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|nonrec|unsafe|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|class(?:\s+inductive)?|inductive|opaque|axiom)\s+"
    r"(?:\([^)]*\)\s*)?([^\s:({\[]+)")
NS = re.compile(r"^\s*namespace\s+(\S+)")
SEC = re.compile(r"^\s*(?:noncomputable\s+)?section\b\s*(\S*)")
END = re.compile(r"^\s*end\b\s*(\S*)")


def tracked_lean():
    out = subprocess.run(["git", "ls-files", "*.lean"], capture_output=True, text=True, check=True).stdout
    return [f for f in out.splitlines() if f and os.path.isfile(f)]


def split(text):
    """Segments (is_comment, start, end) of a Lean source: nested /- -/ blocks and -- line comments are comments;
    string literals in code are code."""
    segs, i, n, start, depth = [], 0, len(text), 0, 0
    while i < n:
        if depth == 0:
            if text.startswith("--", i):
                if i > start:
                    segs.append((False, start, i))
                j = text.find("\n", i)
                j = n if j < 0 else j
                segs.append((True, i, j))
                i = start = j
                continue
            if text.startswith("/-", i):
                if i > start:
                    segs.append((False, start, i))
                start, depth, i = i, 1, i + 2
                continue
            if text[i] == '"':
                j = i + 1
                while j < n and text[j] != '"':
                    j += 2 if text[j] == "\\" else 1
                i = j + 1
                continue
            if text.startswith("'\"'", i) or text.startswith("'\\\"'", i):
                i += 3 if text[i + 1] == '"' else 4
                continue
            i += 1
        else:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
                if depth == 0:
                    segs.append((True, start, i))
                    start = i
            else:
                i += 1
    if start < n:
        segs.append((depth > 0, start, n))
    return segs


def code_only(text):
    out = list(text)
    for is_c, a, b in split(text):
        if is_c:
            for k in range(a, b):
                if out[k] != "\n":
                    out[k] = " "
    return "".join(out)


def names_of(files):
    """Full names of declarations and namespaces (and every dotted prefix of them)."""
    names = set()
    for f in files:
        try:
            code = code_only(open(f, encoding="utf-8").read())
        except (UnicodeDecodeError, OSError):
            continue
        stack = []  # entries: list of components (namespace) or None (section)
        for line in code.split("\n"):
            m = NS.match(line)
            if m:
                comps = m.group(1).split(".")
                stack.append(comps)
                names.add(".".join(c for e in stack if e for c in e))
                continue
            m = END.match(line)
            if m:
                if stack:
                    stack.pop()
                continue
            m = SEC.match(line)
            if m:
                stack.append(None)
                continue
            m = DECL.match(line)
            if m:
                nm = m.group(1)
                if nm.startswith("_root_."):
                    full = nm[len("_root_."):]
                else:
                    full = ".".join([c for e in stack if e for c in e] + [nm])
                names.add(full)
    pref = set()
    for nm in names:
        parts = nm.split(".")
        for k in range(1, len(parts)):
            pref.add(".".join(parts[:k]))
    return names | pref


def read_moves(path):
    moves = {}
    for line in open(path, encoding="utf-8"):
        p = line.rstrip("\n").split("\t")
        if len(p) >= 2 and p[0] and not p[0].startswith("#"):
            moves[p[0]] = p[1]
    return moves


def maps(moves):
    modmap = {o[:-5].replace("/", "."): n[:-5].replace("/", ".") for o, n in moves.items()
              if o.endswith(".lean") and n.endswith(".lean")}
    pathmap = {}
    for o, n in moves.items():
        pathmap[o] = n
        if o.startswith(LIB + "/") and n.startswith(LIB + "/") and o.count("/") >= 2:
            pathmap[o[len(LIB) + 1:]] = n[len(LIB) + 1:]
    folders = set()
    for o in moves:
        d = os.path.dirname(o)
        while d and d != LIB:
            folders.add(d)
            d = os.path.dirname(d)
    staying_dirs = {os.path.dirname(f) for f in tracked_now() if f not in moves}
    gone = {d for d in folders if not any(s == d or s.startswith(d + "/") for s in staying_dirs)}
    return modmap, pathmap, gone


_TRACKED = None


def tracked_now():
    global _TRACKED
    if _TRACKED is None:
        out = subprocess.run(["git", "ls-files"], capture_output=True, text=True, check=True).stdout
        _TRACKED = [f for f in out.splitlines() if f]
    return _TRACKED


def scan(f, text, modmap, pathmap, gone_mods, names):
    """Rewritten text and a list of (kind, line, old, new) events for one file."""
    events, out, pos = [], [], 0
    line_of = lambda k: text.count("\n", 0, k) + 1
    for is_c, a, b in split(text):
        if not is_c:
            continue
        seg = text[a:b]
        reps = []
        for m in DOTTED.finditer(seg):
            tok = m.group(1)
            if tok in modmap:
                if tok in names:
                    events.append(("skip-name", line_of(a + m.start(1)), tok, modmap[tok]))
                else:
                    reps.append((m.start(1), m.end(1), modmap[tok]))
                    events.append(("module", line_of(a + m.start(1)), tok, modmap[tok]))
                continue
            # a name wrapped over a line break: `A.B.` at the end of a line and `C` at the start of the next
            rest = seg[m.end(1):]
            w = re.match(r"\.`?[ \t]*\n[ \t]*(?:--[ \t]*)?`?(" + IDENT + r"(?:\." + IDENT + r")*)", rest)
            if w:
                joined = tok + "." + w.group(1)
                if joined in modmap:
                    events.append(("wrapped", line_of(a + m.start(1)), joined, modmap[joined]))
                    continue
            if any(tok.startswith(g + ".") for g in gone_mods) and tok not in names:
                events.append(("old-prefix", line_of(a + m.start(1)), tok, ""))
        for m in PATH.finditer(seg):
            p = m.group(1)
            if p in pathmap:
                reps.append((m.start(1), m.end(1), pathmap[p]))
                events.append(("path", line_of(a + m.start(1)), p, pathmap[p]))
        reps.sort()
        out.append(text[pos:a])
        q = 0
        for s, e, new in reps:
            out.append(seg[q:s])
            out.append(new)
            q = e
        out.append(seg[q:])
        pos = b
    out.append(text[pos:])
    return "".join(out), events


def folder_mentions(f, text, gone, pathmap):
    """Mentions of a folder that no longer exists (LatticeProb/X/ or X/), outside moved file paths; the deepest wins."""
    forms = {}
    for d in gone:
        forms[d] = d
        if d.startswith(LIB + "/"):
            forms[d[len(LIB) + 1:]] = d
    pat = re.compile(r"(?<![A-Za-z0-9_./-])(" + "|".join(re.escape(x) for x in sorted(forms, key=len, reverse=True))
                     + r")(?=/|[^A-Za-z0-9_/-]|$)") if forms else None
    ev = []
    if not pat:
        return ev
    for is_c, a, b in split(text):
        if not is_c:
            continue
        seg = text[a:b]
        covered = [(m.start(1), m.end(1)) for m in PATH.finditer(seg) if m.group(1) in pathmap]
        for m in pat.finditer(seg):
            if any(s <= m.start(1) < e for s, e in covered):
                continue
            if "/" not in m.group(1) and not seg.startswith("/", m.end(1)):
                continue  # a bare word such as Order or Data is a folder mention only when a path follows
            ev.append(("folder", text.count("\n", 0, a + m.start(1)) + 1, m.group(1), ""))
    return ev


def main(argv):
    if len(argv) < 3 or argv[1] not in ("plan", "apply"):
        sys.exit(__doc__)
    moves = read_moves(argv[2])
    modmap, pathmap, gone = maps(moves)
    files = tracked_lean()
    names = names_of(files)
    gone_mods = {d.replace("/", ".") for d in gone}
    rows, kinds, changed = [], Counter(), 0
    for f in sorted(files):
        try:
            text = open(f, encoding="utf-8").read()
        except (UnicodeDecodeError, OSError):
            continue
        new, ev = scan(f, text, modmap, pathmap, gone_mods, names)
        ev += folder_mentions(f, text, gone, pathmap)
        if is_frozen(f):
            ev = [("frozen", ln, o, n) if k in ("module", "path", "folder") else (k, ln, o, n) for k, ln, o, n in ev]
            new = text
        for k, ln, o, n in ev:
            kinds[k] += 1
            rows.append((f, ln, k, o, n))
        if new != text:
            changed += 1
            if argv[1] == "apply":
                open(f, "w", encoding="utf-8").write(new)
    rows.sort()
    if len(argv) > 3:
        with open(argv[3], "w", encoding="utf-8") as fh:
            fh.write("file\tline\tkind\told\tnew\n")
            for r in rows:
                fh.write("\t".join(map(str, r)) + "\n")
    print(f"names {len(names)}; modules mapped {len(modmap)}; moved folders gone {len(gone)}")
    print(f"{'rewritten' if argv[1] == 'apply' else 'would rewrite'}: {kinds['module']} module names and "
          f"{kinds['path']} file paths in {changed} files")
    print(f"left (hand edit or true): skip-name {kinds['skip-name']}, wrapped {kinds['wrapped']}, "
          f"folder {kinds['folder']}, old-prefix (not a moved module) {kinds['old-prefix']}")
    if kinds["frozen"]:
        print(f"frozen (pinned comparator files, not edited): {kinds['frozen']}")


if __name__ == "__main__":
    main(sys.argv)

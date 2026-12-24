#!/usr/bin/env python3
"""How many short lemmas of a library can agda-session prove again?   agda-session-bench.py LIBRARY_SRC WORKDIR COUNT SEED [ARMS]

AGDA_SESSION names another version of agda-session to measure; use the same seed and another WORKDIR to compare the two.

One-line proofs are drawn at random, each is replaced by a hole in a copy of its module, and the search does not get the
lemma itself, nor any lemma of the same short name. The goals are written to WORKDIR/goals.json before anything is solved.
"""
import importlib.machinery, importlib.util, json, os, random, re, sys, time
from pathlib import Path
l = importlib.machinery.SourceFileLoader("session", os.environ.get("AGDA_SESSION") or str(Path(__file__).with_name("agda-session")))
S = importlib.util.module_from_spec(importlib.util.spec_from_loader("session", l)); l.exec_module(S)
src, work, count, seed = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), int(sys.argv[3]), int(sys.argv[4])
r = random.Random(seed); (work / "src").mkdir(parents=True, exist_ok=True)
(work / "bench.agda-lib").write_text(f"name: bench\ninclude: src\ndepend: standard-library agda-tensor-geometry agda-linear-algebra agda-polynomial-algebra\n")

def lemmas(f):
    """Top-level lemmas stated in one line and proved in the next one; definitions of data are left out."""
    t = f.read_text()
    for m in re.finditer(r"(?m)^([^\s{(]+) : (.*(?:≡|≤|<|∣|∈|≈|↭).*)\n(\1(?: [^={\n]*)?) = (\S.*)\n(?=\n|\S)", t):
        if len(m[4]) < 90 and "λ" not in m[4] and not re.search(rf"(?m)^{re.escape(m[1])}\b.*=", t[m.end():]):
            yield m
files = sorted(f for f in src.rglob("*.agda") if f.stat().st_size < 15000 and not re.search("Example|unfinished|Rad|A10|A9|Clip", f.name))
r.shuffle(files)
goals = []
for f in files:
    if len(goals) >= count: break
    ms = list(lemmas(f)); t = f.read_text(); mod = ".".join(f.relative_to(src).with_suffix("").parts)
    if not ms or not re.search(rf"(?m)^module {re.escape(mod)}\b", t): continue
    m = r.choice(ms); name = f"Goal{len(goals)}"
    (work / "src" / f"{name}.agda").write_text(re.sub(rf"(?m)^module {re.escape(mod)}\b", f"module {name}", t[:m.start(4)] + "{!!}" + t[m.end(4):]))
    goals.append({"file": name, "module": mod, "lemma": m[1], "statement": m[2], "proof": m[4]})
(work / "goals.json").write_text(json.dumps(goals, ensure_ascii=False, indent=1))
ARMS = tuple(sys.argv[5].split(",")) if len(sys.argv) > 5 else ("auto", "direct", "hints", "equations", "rewrite")
for g in goals:
    f = work / "src" / f"{g['file']}.agda"
    t = time.time(); q = S.ask(work, {"op": "goals", "file": str(f)}); g["load"] = round(time.time() - t, 1)
    if q.get("error") or not q.get("goals"):
        g["error"] = str(q.get("error"))[:300]
    else:
        for a in ARMS:
            t = time.time(); x = S.solve(work, str(f), q["goals"][0]["hole"], hidden=[g["lemma"]], arms=(a,), outside=False)
            g[a] = {"found": x.get("found"), "seconds": round(time.time() - t, 2), "note": str(x.get("error") or "")[:80]}
            g["premises"] = x.get("premises") or g.get("premises")
    print(json.dumps({k: v for k, v in g.items() if k not in ("statement", "premises")}, ensure_ascii=False), flush=True)
    (work / "results.json").write_text(json.dumps(goals, ensure_ascii=False, indent=1))
S.ask(work, {"op": "stop"}, start=False)
ok = [g for g in goals if "error" not in g]
print(len(goals), "goals,", len(ok), "loaded;", {a: sum(bool(g[a]["found"]) for g in ok) for a in ARMS}, "any:", sum(any(g[a]["found"] for a in ARMS) for g in ok))

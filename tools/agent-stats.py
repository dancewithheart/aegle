#!/usr/bin/env python3
"""Where do agents spend their time?   agent-stats.py [--days N] [--match TEXT] [--since TIME]

Reads the transcripts that Claude Code keeps, and appends to two permanent logs in $AGENT_LOG (~/agda_research/agent-log):
  calls.jsonl   one line per tool call: time, agent, kind, seconds, failed, and the query for searches
  agents.json   one record per agent: tokens, and seconds in the model, in tools and waiting for a message
Agents write nothing themselves. Transcripts may be deleted after some weeks; these logs stay.
"""
import argparse, collections, datetime as D, json, os, re, time
from pathlib import Path
ROOT = Path.home() / ".claude/projects"
LOG = Path(os.environ.get("AGENT_LOG", Path.home() / "agda_research/agent-log"))
SEARCH = r"(?:aegle-local\"?|\baegle|\$\{?A(?:EGLE)?\}?\"?)\s+(find|lookup|import|outline|uses|deps|apply|analogues|search)\b"

def kind(name, i):
    c = str(i.get("command", ""))
    if name in ("Edit", "Write", "NotebookEdit"): return "edit"
    if name in ("Read", "Grep", "Glob"): return "read"
    if name == "Agent": return "start agent"
    if name != "Bash": return "other"
    if re.search(r"\bsleep\s+[\d$]|\btail -f\b", c): return "sleep"          # waiting for something else, by polling
    if re.search(r"agda-check\.sh|lemmas-\d+/check\.sh|\bcheck\.sh\s|bin/agda\b", c) and not re.match(r"\s*(cat|sed|grep|rg|head)\b", c): return "agda check"
    if "agda-session" in c: return "agda session"
    if re.search(SEARCH, c): return "aegle"
    if re.search(r"\bgit\b", c): return "git"
    if re.search(r"\b(rg|grep|sed|cat|ls|find|head|tail)\b", c) and not re.search(r"<<|>\s*\S+\.agda|sed -i", c): return "read"
    if re.search(r"<<|sed -i|python3 -", c): return "edit"
    return "other"

def read(path):
    """The events of one transcript: model steps, tool calls and messages from outside."""
    t = lambda s: D.datetime.fromisoformat(s.replace("Z", "+00:00")).timestamp()
    ends, pend, calls, tokens, models, first = {}, {}, [], {}, collections.Counter(), ""
    marks = []                                                   # (time, "in" | "out"): input to and output of the model
    for line in open(path, errors="ignore"):
        try: d = json.loads(line)
        except ValueError: continue
        if d.get("type") not in ("user", "assistant") or not d.get("timestamp"): continue
        now, m = t(d["timestamp"]), d.get("message") or {}
        blocks = m.get("content") if isinstance(m.get("content"), list) else []
        if d["type"] == "assistant":
            if m.get("model") == "<synthetic>": continue
            marks.append((now, "out")); models[m.get("model")] += 1
            if m.get("usage"): tokens[m.get("id")] = m["usage"]
            for b in blocks:
                if b.get("type") == "tool_use": pend[b["id"]] = (now, b.get("name"), b.get("input") or {})
        else:
            done = [b for b in blocks if isinstance(b, dict) and b.get("type") == "tool_result"]
            if not done:
                if not first: first = (m["content"] if isinstance(m.get("content"), str) else " ".join(b.get("text", "") for b in blocks))[:200]
                marks.append((now, "message"))
            for b in done:
                if b.get("tool_use_id") not in pend: continue
                t0, name, i = pend.pop(b["tool_use_id"]); marks.append((now, "in"))
                c = b.get("content"); text = c if isinstance(c, str) else " ".join(x.get("text", "") for x in c or [] if isinstance(x, dict))
                k = kind(name, i); r = dict(id=b["tool_use_id"], start=round(t0, 1), seconds=round(now - t0, 1), kind=k, failed=bool(b.get("is_error")))
                if k == "sleep": r["command"] = str(i.get("command", ""))[:300]
                cmd = str(i.get("command", ""))
                if k == "aegle":
                    r["query"] = cmd[:400]; r["empty"] = bool(re.search(r"^(No (declaration|file or module|statement|match)|0 of 0|0 matches)|Nothing matches", text, re.M))
                if k == "agda check":
                    r["file"] = (re.findall(r"[\w./~-]+\.agda", cmd) or [""])[-1]
                    x = re.search(r"exit(?: code)? (\d+)", text, re.I); r["exit"] = int(x[1]) if x else (1 if r["failed"] else 0)
                calls.append(r)
    marks.sort(); model = wait = 0
    for (a, x), (b, y) in zip(marks, marks[1:]):
        if y == "out": model += b - a                              # the model was working since its last input or output
        elif y == "message" and x == "out": wait += b - a          # the agent had finished, or waited for others
    s = lambda k: sum(u.get(k) or 0 for u in tokens.values())
    return calls, dict(start=marks[0][0] if marks else 0, end=marks[-1][0] if marks else 0, model=models.most_common(1)[0][0] if models else "",
        model_s=round(model), wait_s=round(wait), steps=len(tokens), output=s("output_tokens"),
        fresh=s("input_tokens") + s("cache_creation_input_tokens"), cached=s("cache_read_input_tokens"), first=first)

def update(days):
    LOG.mkdir(parents=True, exist_ok=True); af = LOG / "agents.json"
    agents = json.loads(af.read_text()) if af.exists() else {}
    cf = LOG / "calls.jsonl"; known = {json.loads(l)["id"] for l in open(cf)} if cf.exists() else set()
    with open(cf, "a") as out:
        for p in ROOT.rglob("*.jsonl"):
            st = p.stat(); key = str(p.relative_to(ROOT))
            if st.st_mtime < time.time() - days * 86400 or agents.get(key, {}).get("size") == st.st_size: continue
            calls, a = read(p)
            for c in calls:
                if c["id"] not in known: known.add(c["id"]); out.write(json.dumps({"agent": key, **c}, ensure_ascii=False) + "\n")
            agents[key] = {"size": st.st_size, **a}
    tmp = af.with_suffix(".tmp"); tmp.write_text(json.dumps(agents, ensure_ascii=False, indent=0)); tmp.replace(af)
    return agents, [json.loads(l) for l in open(cf)]

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("--days", type=float, default=2); ap.add_argument("--match", default=""); ap.add_argument("--since", default=""); ap.add_argument("--top", type=int, default=8)
    o = ap.parse_args(); agents, calls = update(o.days)
    t0 = D.datetime.fromisoformat(o.since).timestamp() if o.since else time.time() - o.days * 86400
    ag = {k: a for k, a in agents.items() if o.match in k and a["end"] >= t0 and a["steps"]}
    cs = [c for c in calls if c["agent"] in ag and c["start"] >= t0]
    print(f"{len(ag)} agents, {len(cs)} tool calls")
    print(f"model working {sum(a['model_s'] for a in ag.values())/3600:.1f} h, waiting for a message {sum(a['wait_s'] for a in ag.values())/3600:.1f} h (whole transcripts)")
    by = collections.defaultdict(list)
    for c in cs: by[c["kind"]].append(c)
    for k, v in sorted(by.items(), key=lambda x: -sum(c["seconds"] for c in x[1])):
        s = sorted(c["seconds"] for c in v)
        print(f"{k:13} {len(v):6} calls {sum(s)/3600:7.2f} h  median {s[len(s)//2]:6.1f} s  p90 {s[int(.9*len(s))]:7.1f} s  failed {sum(c['failed'] for c in v):4}")
    runs = collections.defaultdict(list)
    for c in sorted(by.get("agda check", []), key=lambda c: c["start"]):
        if c.get("file"): runs[c["agent"], c["file"].split("/")[-1]].append(c)
    stuck = sorted(((len(v), sum(c["seconds"] for c in v) / 60, k) for k, v in runs.items() if len(v) >= 8), reverse=True)
    print(f"files checked 8 times or more by one agent: {len(stuck)} of {len(runs)}, {sum(n for n, _, _ in stuck)} of {sum(map(len, runs.values()))} checks")
    for n, m, (a, f) in stuck[:o.top]: print(f"  {n:3} checks {m:6.1f} min  {f}  {a.split('/')[-1][:20]}")
    q = by.get("aegle", []); print(f"aegle: {sum(c.get('empty', False) for c in q)} of {len(q)} commands had an empty answer")

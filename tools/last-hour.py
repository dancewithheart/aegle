#!/usr/bin/env python3
"""Agda checks of the last hour (or N minutes: last-hour.py N): exits, times, and every slow or stopped check."""
import collections, datetime, os, sys
minutes = int(sys.argv[1]) if len(sys.argv) > 1 else 60
now, exits, run, wait, slow = datetime.datetime.now(), collections.Counter(), 0, 0, []
for line in open(os.path.expanduser('~/agda_research/agda-check-times.tsv')):
    f = line.rstrip('\n').split('\t')
    try: t = datetime.datetime.fromisoformat(f[0]).replace(tzinfo=None)
    except ValueError: continue
    if (now - t).total_seconds() > 60 * minutes: continue
    d = dict(x.split('=', 1) for x in f if '=' in x)
    r = float(d.get('run') or 0); run += r; wait += float(d.get('wait') or d.get('queue') or 0); exits[d.get('exit')] += 1
    if r > 40 or d.get('exit') in ('251', '124', '77'):
        slow.append((f[0][11:19], os.path.basename(f[1]), f[2], r, f"{int(d.get('rss_kb') or 0)/1e6:.1f}GB", 'exit', d.get('exit')))
print(dict(exits), f'running {run/60:.1f} min, waiting {wait/60:.1f} min')
for s in slow: print(*s)

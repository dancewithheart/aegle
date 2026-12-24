"""Compare separate Agda processes with forked children that share loaded modules.
Usage: bench.py MODULE...   (paths below tree/src; their interfaces are removed first)"""
import glob, os, re, subprocess, sys, time
D = os.path.dirname(os.path.abspath(__file__)); T = D + '/tree'
AGDA = os.path.expanduser('~/.local/opt/agda/current/bin/agda')
mods = sys.argv[1:]
flags = ['--safe', '--without-K']
rts = lambda *a: ['+RTS', *a, '-RTS']

def clean():
    for m in mods:
        for f in glob.glob(f'{T}/_build/*/agda/src/{m}.agdai'): os.remove(f)

def tree_pids(root):
    kids, todo, out = {}, [root], []
    for p in filter(str.isdigit, os.listdir('/proc')):
        try: kids.setdefault(int(open(f'/proc/{p}/stat').read().rsplit(')', 1)[1].split()[1]), []).append(int(p))
        except OSError: pass
    while todo:
        p = todo.pop(); out.append(p); todo += kids.get(p, [])
    return out

def measure(roots, done):
    """Peak of total proportional memory, and of the private memory of any process."""
    peak, private = 0, {}
    while not done():
        total = 0
        for r in roots:
            for p in tree_pids(r):
                try: s = open(f'/proc/{p}/smaps_rollup').read()
                except OSError: continue
                g = lambda k: int(re.search(k + r':\s+(\d+)', s)[1]) if k in s else 0
                total += g('Pss'); private[p] = max(private.get(p, 0), g('Private_Dirty'))
        peak = max(peak, total); time.sleep(0.1)
    return peak // 1024, sorted(v // 1024 for v in private.values())

def separate(parallel):
    clean(); t = time.time(); peaks = []
    groups = [mods] if parallel else [[m] for m in mods]
    for g in groups:
        ps = [subprocess.Popen([AGDA, *flags, *rts('-M3G', '-A256M'), f'src/{m}.agda'], cwd=T,
              stdin=subprocess.DEVNULL, stdout=open(T+'/'+m.replace('/','.')+'.log','w')) for m in g]
        peaks.append(measure([p.pid for p in ps], lambda: all(p.poll() is not None for p in ps))[0])
        assert all(p.returncode == 0 for p in ps), [p.returncode for p in ps]
    print(f'separate parallel={parallel}: {time.time()-t:.1f} s, peak {max(peaks)} MB', flush=True)

def forked(*opts):
    clean()
    imports = {l.split('import')[1].split()[0] for m in mods for l in open(f'{T}/src/{m}.agda')
               if re.match(r'\s*(open )?import ', l)} - {m.replace('/', '.') for m in mods}
    warm = f'{T}/src/Warm.agda'
    open(warm, 'w').write('{-# OPTIONS --safe --without-K #-}\nmodule Warm where\n' + ''.join(f'import {i}\n' for i in sorted(imports)))
    t = time.time()
    p = subprocess.Popen([D + '/agda-fork', 'src/Warm.agda', *flags, *rts(*opts)], cwd=T, text=True,
                         stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    for l in p.stdout:
        if l.startswith(('loaded', 'collected')) or 'rror' in l: print('  ', l.strip())
        if l.startswith('collected'): break
    assert p.poll() is None, p.wait()
    early = [m for m in mods if glob.glob(f'{T}/_build/2.10.0/agda/src/{m}.agdai')]
    print('   already checked while loading:', early)
    loaded = time.time()
    p.stdin.write(''.join(f'src/{m}.agda\n' for m in mods)); p.stdin.close()
    peak, private = measure([p.pid], lambda: p.poll() is not None)
    p.stdout.read()
    for m in mods: print('  ', m, open(f'{T}/src/{m}.agda.out').read().strip().splitlines()[-1])
    print(f'forked {opts}: load {loaded-t:.1f} s, checks {time.time()-loaded:.1f} s, peak {peak} MB, private {private} MB', flush=True)

if __name__ == '__main__':
    separate(False); separate(True)
    forked('-M6G', '-A64M', '-N1'); forked('-M6G', '-A64M', '-O4G', '-N1')

"""run jobs 'name | args' of job files with N workers; a job is done when its log has 'FOUND (printed lines)'.
logs: /home/user/work/logs/<name>_part<k>.log (each restart = new part, --resume over earlier parts)."""
import sys, os, subprocess, time, glob
N = int(sys.argv[1]); files = sys.argv[2:]
LOG = '/home/user/work/logs'; CACHE = '/home/user/work/cache'
env = dict(os.environ, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
def jobs():
    out = []
    for f in files:
        for l in open(f):
            l = l.strip()
            if not l or l.startswith('#'): continue
            name, a = [x.strip() for x in l.split('|', 1)]
            out.append((name, a))
    return out
def done(name):
    return any('FOUND (printed lines)' in open(p).read() for p in glob.glob('%s/%s_part*.log' % (LOG, name)))
def external():
    out = []
    for d in os.listdir('/proc'):
        if d.isdigit():
            try:
                c = open('/proc/%s/cmdline' % d).read().replace('\0', ' ')
                st = open('/proc/%s/stat' % d).read().split()[2]
            except Exception:
                continue
            if 'kcs.py' in c and st != 'Z':
                out.append(c)
    return out
run = {}
while True:
    for name, pr in list(run.items()):
        if pr.poll() is not None:
            del run[name]
    ext = [c for c in external() if not any(pr.pid and c == ' '.join(pr.args) + ' ' for pr in run.values())]
    extn = [n for n, a in jobs() if any((' ' + a + ' ') in c for c in ext)]
    todo = [(n, a) for n, a in jobs() if n not in run and n not in extn and not done(n)
            and not os.path.exists('%s/%s.skip' % (LOG, n))]
    if not todo and not run:
        break
    for name, a in todo:
        if len(run) + len(extn) >= N: break
        parts = sorted(glob.glob('%s/%s_part*.log' % (LOG, name)))
        k = len(parts) + 1
        res = ['--resume', ':'.join(parts)] if parts else []
        cmd = ['python3', '/home/user/c555d9/kcs.py'] + a.split() + ['--cache', CACHE]
        lf = open('%s/%s_part%d.log' % (LOG, name, k), 'w')
        lf.write('# cmd: %s\n' % ' '.join(cmd)); lf.flush()
        run[name] = subprocess.Popen(cmd, stdout=lf, stderr=subprocess.STDOUT, env=env)
        print(time.strftime('%H:%M:%S'), 'start', name, 'part', k, flush=True)
    time.sleep(20)
print('all done', flush=True)

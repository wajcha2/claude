"""cache_gc.py -- free disk: delete cached flattenings (live/cache/<tag>/r<r>_<lam>_<mu>_<nu>.npy) of targets whose family-B
lattices are finished (summary line) in the logs of the jobs that alone use that cache (d9_455_dir1_B, d9_555_B and their
--bmin complements *_big; every aux listed in the job must be summarised).  The dir-0 cache is shared with the family-A job (all targets of a source) and is kept.
usage: python3 cache_gc.py [--dry]"""
import os, re, sys, glob
HERE = os.path.dirname(os.path.abspath(__file__))
JOBS = {'d9_455_dir1_B': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_srca3d7b922', [1]), 'd9_555_B': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_srca3d7b922', [1]),
        'd9_455_dir1_B_big': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_srca3d7b922', [1]), 'd9_555_B_big': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_srca3d7b922', [1]),
        'd9_455_dir0_B_p3': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_src2307563d', [1]),      # ax1 dir 0 = the lam_1 >= 6 pass only (src a3d7b922 = sources lam_1 >= 7, 2307563d = lam_1 >= 6)
        'd9_555_B_p3': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_src2307563d', [1]),
        'd9_455_dir1_B_p3': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_src2307563d', [1]),
        'd9_455_dir0_B_p3_big': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_src2307563d', [1]),
        'd9_455_dir0_B_p4': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_src96259e42', [1]),     # sources lam_1 >= 5 (4 rows)
        'd9_455_dir0_B_p4_mid': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_src96259e42', [1]),
        'd9_555_B_p4': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_srce9d6342a', [1]),        # sources lam_1 >= 5 (5 rows)
        'd9_555_B_p4_mid': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_srce9d6342a', [1]),
        'd9_455_dir1_B_p4': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_srce9d6342a', [1]),
        'd9_455_dir1_B_p4_mid': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_srce9d6342a', [1]),
        'd9_455_dir0_B_p5': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', [1]),     # sources lam_1 >= 4
        'd9_455_dir0_B_p5_mid': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', [1]),
        'd9_455_dir0_B_p5_mid2': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', [1]),
        'd9_455_dir0_B_p5_mid3': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', [1]),
        'd9_455_dir0_B_p5_mid4': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', [1]),
        'd9_455_dir0_B_p5_mid5': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', [1]),
        'd9_455_dir0_B_p5_mid6': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', [1]),
        'd9_455_dir0_B_p5_mid7': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', [1]),
        'd9_555_B_p5': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_srccb9e46f4', [1]),
        'd9_555_B_p5_mid': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_srccb9e46f4', [1]),
        'd9_555_B_p5_mid2': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_srccb9e46f4', [1]),
        'd9_555_B_p5_mid3': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_srccb9e46f4', [1]),
        'd9_455_dir1_B_p5': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_srccb9e46f4', [1]),
        'd9_455_dir1_B_p5_mid': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_srccb9e46f4', [1]),
        'd9_455_dir1_B_p5_mid2': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_srccb9e46f4', [1]),
        'd9_455_dir1_B_p5_mid3': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_srccb9e46f4', [1]),     # its own cache only (the pattern:2 cache is in use by d9_555_B_big)
        'd9_555_D': ('n5-5-5_d9_s5_dir0_r9-10_*_ax2_srca3d7b922', [2]),     # family D (aux 2), its own caches
        'd9_455_dir1_D': ('n4-5-5_d9_s5_dir1_r8-9_*_ax2_srca3d7b922', [2]),
        'd9_555_D_mid': ('n5-5-5_d9_s5_dir0_r9-10_*_ax2_srca3d7b922', [2]),
        'd9_455_dir1_D_mid': ('n4-5-5_d9_s5_dir1_r8-9_*_ax2_srca3d7b922', [2]),
        'd9_555_D_mid2': ('n5-5-5_d9_s5_dir0_r9-10_*_ax2_srca3d7b922', [2]),
        'd9_455_dir1_D_mid2': ('n4-5-5_d9_s5_dir1_r8-9_*_ax2_srca3d7b922', [2]),
        'd9_555_D_mid3': ('n5-5-5_d9_s5_dir0_r9-10_*_ax2_srca3d7b922', [2]),
        'd9_455_dir1_D_mid3': ('n4-5-5_d9_s5_dir1_r8-9_*_ax2_srca3d7b922', [2])}
# unfinished jobs that re-test targets other jobs already finished (e.g. all subsets where those used at most 3 members):
# while such a job has no final summary line, the flattenings in its cache directories of targets whose compressed size lies
# in its band [bmin, bmax] are kept (2026-11-21; per band since 2026-11-23, so that large finished targets of other jobs
# sharing the directory are still freed)
PROTECT = {'d9_455_dir0_B_p5_all': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', 0, 2000),
           'd9_555_B_p5_all': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_srccb9e46f4', 0, 2000),
           'd9_455_dir1_B_p5_all': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_srccb9e46f4', 0, 2000),
           'd9_455_dir0_B_p5_mid_all': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', 2000, 3000),
           'd9_555_B_p5_mid_all': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_srccb9e46f4', 2000, 3000),
           'd9_455_dir1_B_p5_mid_all': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_srccb9e46f4', 2000, 3000),
           'd9_455_dir0_B_p5_mid2_all': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', 3000, 4000),
           'd9_455_dir0_B_p5_mid3_all': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', 4000, 5000),
           'd9_455_dir0_B_p5_mid4_all': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', 5000, 6000),
           'd9_455_dir0_B_p5_mid5_all': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', 6000, 8000),
           'd9_455_dir0_B_p5_mid6_all': ('n4-5-5_d9_s5_dir0_r8-9_*_ax1_srcb2a8ea26', 8000, 11000),
           'd9_555_B_p5_mid2_all': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_srccb9e46f4', 3000, 4000),
           'd9_455_dir1_B_p5_mid2_all': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_srccb9e46f4', 3000, 4000),
           'd9_455_dir1_B_p5_mid3_all': ('n4-5-5_d9_s5_dir1_r8-9_*_ax1_srccb9e46f4', 4000, 5000),
           'd9_555_B_p5_mid3_all': ('n5-5-5_d9_s5_dir0_r9-10_*_ax1_srccb9e46f4', 4000, 5000)}
def summarised(job):
    """targets (mu, nu) -> size with a lattice summary line (members=) in the logs of job"""
    out = {}
    for f in glob.glob(os.path.join(HERE, 'logs', 'jobs', '%s_part*.log' % job)):
        for l in open(f):
            m = re.match(r'famB mn=(\S+)\|(\S+) members=\d+ size=(\d+)', l)
            if m:
                out[(m.group(1), m.group(2))] = int(m.group(3))
    return out
# (2026-12-13) a protecting job's own finished targets are no longer protected: once it has summarised (mu, nu) (and so
# also skipped its mirror) it needs those flattenings no more; the every-subset jobs are in JOBS too, so their finished
# targets are freed (the dir-0 cache had grown to 19 GB with the finished targets of mid5_all and mid6_all)
protected = {}
for job, (pat, lo, hi) in PROTECT.items():
    if not any(' total ' in l for f in glob.glob(os.path.join(HERE, 'logs', 'jobs', '%s_part*.log' % job)) for l in open(f)):
        own = set(summarised(job))
        for d in glob.glob(os.path.join(HERE, 'live', 'cache', pat)):
            protected.setdefault(d, []).append((lo, hi, own))
for job, (pat, lo, hi) in PROTECT.items():
    JOBS.setdefault(job, (pat, [1]))
dry = '--dry' in sys.argv
freed = 0
size = {}
for job, (pat, auxes) in JOBS.items():
    done = {}
    for f in glob.glob(os.path.join(HERE, 'logs', 'jobs', '%s_part*.log' % job)):
        for l in open(f):
            # only lattice summaries (members=): a 'SKIPPED' line of the bmax job is a target the --bmin job computes
            m = re.match(r'famB(?:\(aux=(\d+)\))? mn=(\S+)\|(\S+) members=\d+ size=(\d+)', l)
            if m:
                done.setdefault((m.group(2), m.group(3)), set()).add(int(m.group(1) or 1))
                size[(m.group(2), m.group(3))] = int(m.group(4))
    fin = {mn for mn, a in done.items() if set(auxes) <= a}
    for d in glob.glob(os.path.join(HERE, 'live', 'cache', pat)):
        bands = protected.get(d, [])
        for fn in os.listdir(d):
            m = re.match(r'r\d+_[^_]+_([^_]+)_([^_.]+)\.npy$', fn)
            mn = m and (m.group(1), m.group(2))
            if mn and mn in fin and not any(lo <= size.get(mn, -1) <= hi and mn not in own for lo, hi, own in bands):
                path = os.path.join(d, fn)
                freed += os.path.getsize(path)
                if not dry:
                    os.remove(path)
print('%s %.2f GB of finished targets\' flattenings' % ('would free' if dry else 'freed', freed / 2**30))

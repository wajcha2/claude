"""print the finished lines of logs/*.log in which some direction has span < g (to be rerun)"""
import glob, re
for f in sorted(glob.glob('/home/user/claude/separator_search/v455b/logs/*.log')):
    for l in open(f):
        if l.startswith('lam='):
            g = int(re.search(r' g=(\d+) ', l).group(1)); sp = re.search(r'span=([\d,]+)', l)
            if sp and any(int(x) < g for x in sp.group(1).split(',')):
                print(l.rstrip()[:300])

# checklogs.py N T LIVE LOG1 LOG2 : checks the combined logs of a full run. LIVE = number of live cases that program 1 prints with "cases x".
# Program 1: every case 0..LIVE-1 is there once, with all its parts. Program 2: every share once, all with the same totals, and the subtrees add up.
import sys,re,collections
n,T,live=map(int,sys.argv[1:4]); P=collections.defaultdict(list); f=no=0; sec=0.0; junk=0
for l in open(sys.argv[4]):
    m=re.fullmatch(r"part (\d+) (\d+)/(\d+) orbits \d+ \d+ found (\d+) nodes (\d+) secs ([\d.]+) done\n",l)
    if not m: junk+=1; continue
    P[int(m[1])].append((int(m[2]),int(m[3]))); f+=int(m[4]); no+=int(m[5]); sec+=float(m[6])
ok1=junk==0 and set(P)==set(range(live)) and all(sorted(v)==[(r,v[0][1]) for r in range(v[0][1])] for v in P.values())
print(f"{'PASS' if ok1 and f==0 else 'FAIL'} program 1, n={n}, {T} points: {len(P)} of {live} cases, sets found {f}, positions {no}, core-hours {sec/3600:.2f}")
S=[]; f2=st=do=0; s2=0.0; tot=set(); junk=0
for l in open(sys.argv[5]):
    m=re.fullmatch(rf"share (\d+)/(\d+) n={n} T={T} shapes (\d+) cases (\d+) subtrees (\d+) done (\d+) found (\d+) steps (\d+) secs ([\d.]+) end\n",l)
    if not m: junk+=1; continue
    S.append(int(m[1])); tot.add((m[2],m[3],m[4],m[5])); do+=int(m[6]); f2+=int(m[7]); st+=int(m[8]); s2+=float(m[9])
ok2=junk==0 and len(tot)==1 and sorted(S)==list(range(int(min(tot)[0]))) and do==int(min(tot)[3])
print(f"{'PASS' if ok2 and f2==0 else 'FAIL'} program 2, n={n}, {T} points: {len(S)} shares, {do} of {min(tot)[3] if tot else '?'} subtrees, sets found {f2}, steps {st}, core-hours {s2/3600:.2f}"); sys.exit(0 if ok1 and ok2 and f==f2==0 else 1)

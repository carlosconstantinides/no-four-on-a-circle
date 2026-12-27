# checksets.py N T [FILE] : reads sets (formats "SET (x,y) ...", "set c1 c2 ...", "CANON c1 ..."), checks each one exactly and prints the number of
# sets that differ by more than a symmetry, with a fingerprint of the list. Own geometry: angle test / circle equation through three points.
# With RULE=IT in the environment: no four on a line and no isosceles trapezium or rectangle (A399894).
import sys,itertools,hashlib,re,os
n,T=int(sys.argv[1]),int(sys.argv[2])
def four(p,q,r,s):   # on a line, or on a circle: for points on a common circle or line the cross ratio is real
    a=complex(0); f=lambda u,v:(u[0]-v[0],u[1]-v[1]); m=lambda u,v:(u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0]); k=lambda u:(u[0],-u[1])
    num=m(f(p,r),f(q,s)); den=m(f(p,s),f(q,r)); return m(num,k(den))[1]==0
def dd(p,q): return (p[0]-q[0])**2+(p[1]-q[1])**2
def par(p,q,r,s): return (q[0]-p[0])*(s[1]-r[1])==(q[1]-p[1])*(s[0]-r[0])
def trap(p,q,r,s):   # on a line, or a mirror swaps p,q and r,s: pq parallel to rs, and the two other pairs of distances are equal
    if par(p,q,p,r) and par(p,q,p,s): return True
    return any(par(a,b,c,d) and dd(a,c)==dd(b,d) and dd(a,d)==dd(b,c) for a,b,c,d in ((p,q,r,s),(p,r,q,s),(p,s,q,r)))
if os.environ.get('RULE')=='IT': four=trap
def valid(P): return len(set(P))==T and all(0<=x<n and 0<=y<n for x,y in P) and not any(four(*c) for c in itertools.combinations(P,4))
def canon(P):
    o=[]; Q=list(P)
    for _ in range(4):
        Q=[(y,n-1-x) for x,y in Q]; o+=[tuple(sorted(Q)),tuple(sorted((y,x) for x,y in Q))]
    return min(o)
S=set(); bad=tot=0
for l in (open(sys.argv[3]) if len(sys.argv)>3 else sys.stdin):
    if l.startswith("SET"): P=[tuple(map(int,a)) for a in re.findall(r"\((\d+),(\d+)\)",l)]
    elif l.startswith(("set ","CANON ")): P=[divmod(int(z),n) for z in l.split()[1:]]
    else: continue
    tot+=1
    if valid(P): S.add(canon(P))
    else: bad+=1
h=hashlib.sha256(repr(sorted(S)).encode()).hexdigest()[:16]
print(f"n={n} T={T}: read {tot}, invalid {bad}, different sets up to symmetry {len(S)}, fingerprint {h}"); sys.exit(1 if bad or (len(sys.argv)>3 and not S) else 0)   # a file without a single readable set is an error, too

# plant2.py N T SETS BIN KEEP SEED : hidden-set test for program 2. Every set is hidden among KEEP random extra cells, in all 8 orientations.
# The program keeps at least one orientation of every set, so each hidden set must be reported in at least one of its 8 runs.
import sys,random,subprocess,itertools,tempfile,os
n,T=int(sys.argv[1]),int(sys.argv[2]); B=sys.argv[4]; keep=int(sys.argv[5]); random.seed(int(sys.argv[6])); lim=int(sys.argv[7]) if len(sys.argv)>7 else 999
IT=os.environ.get("RULE")=="IT"   # second problem: no isosceles trapezium. Then whole quadruples are switched off instead of circles
def bis(a,b): return (a[0]-b[0],a[1]-b[1],a[0]**2+a[1]**2-b[0]**2-b[1]**2)          # bisector of a, b: 2ux+2vy=w
def same(a,b,c,d): p,q=bis(a,b),bis(c,d); return p[0]*q[1]==p[1]*q[0] and p[0]*q[2]==p[2]*q[0] and p[1]*q[2]==p[2]*q[1]
def badit(q):
    a,b,c,d=[divmod(z,n) for z in q]
    return ((b[0]-a[0])*(c[1]-a[1])==(b[1]-a[1])*(c[0]-a[0]) and (b[0]-a[0])*(d[1]-a[1])==(b[1]-a[1])*(d[0]-a[0])) or same(a,b,c,d) or same(a,c,b,d) or same(a,d,b,c)
def turn(z): x,y=divmod(z,n); return y*n+n-1-x
def flip(z): x,y=divmod(z,n); return (n-1-x)*n+y
def circ(q):   # Ptolemy-free test: equal power of the fourth point, by the 3x3 determinant of differences
    p=[divmod(z,n) for z in q]; o=p[3]; r=[(a-o[0],b-o[1],(a-o[0])**2+(b-o[1])**2) for a,b in p[:3]]
    return r[0][0]*(r[1][1]*r[2][2]-r[1][2]*r[2][1])-r[0][1]*(r[1][0]*r[2][2]-r[1][2]*r[2][0])+r[0][2]*(r[1][0]*r[2][1]-r[1][1]*r[2][0])==0
S=[sorted(map(int,l.split())) for l in open(sys.argv[3]) if l.strip()][:lim]; lines=[]; want=[]; ex=0
for s in S:
    w=[z for q in itertools.combinations(s,4) if badit(q) for z in q] if IT else [z for q in itertools.combinations(s,4) if circ(q) for z in q[:3]]; ex+=bool(w); extra=random.sample([z for z in range(n*n) if z not in s],keep)
    for f in (0,1):
        a,b,c=s,extra,w
        if f: a,b,c=[[flip(z) for z in v] for v in (a,b,c)]
        for r in range(4):
            lines.append(" ".join(map(str,a+b))+" -1 "+" ".join(map(str,c))); want.append(sorted(a)); a,b,c=[[turn(z) for z in v] for v in (a,b,c)]
t=tempfile.NamedTemporaryFile("w",delete=False,dir=os.environ.get("TMPDIR")); t.write("\n".join(lines)+"\n"); t.close(); out=subprocess.run([B,str(T),"plant",t.name],capture_output=True,text=True).stdout; os.unlink(t.name)
res=[]; cur=[]; steps=0
for l in out.split("\n"):
    if l.startswith("set "): cur.append(sorted(map(int,l.split()[1:])))
    elif l.startswith("plant"): res.append(cur); cur=[]; steps+=int(l.split()[-1])
hit=[w in r for w,r in zip(want,res)]; got=sum(any(hit[8*i:8*i+8]) for i in range(len(S)))
print(f"{'PASS' if got==len(S)>0 and len(res)==8*len(S) else 'FAIL'} hidden-set, program 2, n={n} T={T}: found {got} of {len(S)} sets ({sum(hit)} of {len(hit)} orientations; with harmless circles {ex}; steps {steps})")

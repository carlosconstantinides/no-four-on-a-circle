# plant.py N T SETS BIN KEEP SEED : hidden-set test. For every set in SETS (cells x*n+y) take its 8 images, find the cases that should contain an
# image, hide the image among KEEP random further cells and let the search run that case. The search must report exactly the hidden set among its finds.
# Quadruples of the set that do lie on a circle or line are exempted explicitly (binary built with -DEXEMPT).
import sys,random,subprocess,itertools,tempfile,os
n,T=int(sys.argv[1]),int(sys.argv[2]); B=sys.argv[4]; keep=int(sys.argv[5]); random.seed(int(sys.argv[6])); per=int(sys.argv[7]) if len(sys.argv)>7 else 2
IT=os.environ.get("RULE")=="IT"   # second problem: no isosceles trapezium. Then whole quadruples are switched off instead of circles
def bis(a,b): return (a[0]-b[0],a[1]-b[1],a[0]**2+a[1]**2-b[0]**2-b[1]**2)          # bisector of a, b: 2ux+2vy=w
def same(a,b,c,d): p,q=bis(a,b),bis(c,d); return p[0]*q[1]==p[1]*q[0] and p[0]*q[2]==p[2]*q[0] and p[1]*q[2]==p[2]*q[1]
def badit(q):
    a,b,c,d=[divmod(z,n) for z in q]
    return ((b[0]-a[0])*(c[1]-a[1])==(b[1]-a[1])*(c[0]-a[0]) and (b[0]-a[0])*(d[1]-a[1])==(b[1]-a[1])*(d[0]-a[0])) or same(a,b,c,d) or same(a,c,b,d) or same(a,d,b,c)
def act(g,z):
    a,b=divmod(z,n)
    if g&4: a,b=b,a
    if g&1: a=n-1-a
    if g&2: b=n-1-b
    return a*n+b
def on(a,b,c,d):
    (ax,ay),(bx,by),(cx,cy),(dx,dy)=[divmod(z,n) for z in (a,b,c,d)]; ax-=dx;ay-=dy;bx-=dx;by-=dy;cx-=dx;cy-=dy
    return (ax*ax+ay*ay)*(bx*cy-cx*by)-(bx*bx+by*by)*(ax*cy-cx*ay)+(cx*cx+cy*cy)*(ax*by-bx*ay)==0
cases=[]
for l in subprocess.run([B,str(T),"cases","x"],capture_output=True,text=True).stdout.split("\n"):
    w=l.split()
    if w: cases.append((int(w[1]),int(w[3]),int(w[4]),set(map(int,w[6:]))))
tests=[]; nocase=0; exempted=0; sets=[list(map(int,l.split())) for l in open(sys.argv[3]) if l.strip()]
for S in sets:
    assert len(set(S))==T
    for d in (0,1):   # the search relies on two consequences of the rule: at most 3 points and no repeated midpoint in rows and columns. A planted set must respect them.
        ln={}; [ln.setdefault(divmod(z,n)[d],[]).append(divmod(z,n)[1-d]) for z in S]; sm=[a+b for v in ln.values() for a,b in itertools.combinations(v,2)]
        assert max(map(len,ln.values()))<=3 and len(sm)==len(set(sm)),"planted set is not a valid test"
    badq=[q for q in itertools.combinations(S,4) if (badit(q) if IT else on(*q))]; wit=badq if IT else [q[:3] for q in badq]; exempted+=bool(badq); hits=[]
    for g in range(8):
        I=[act(g,z) for z in S]; s=set(I)
        for c,a,b,av in cases:
            if a in s and b in s and not (s&av): hits.append((c,g,I))
    if not any(c>=0 for c,_,_ in hits): nocase+=1; print("NO LIVE CASE for",S)
    for c,g,I in random.sample(hits,min(per,len(hits))):
        rest=[z for z in range(n*n) if z not in I]; extra=random.sample(rest,min(keep,len(rest)))
        tests.append((c,sorted(I),f"{c} "+" ".join(map(str,sorted(I+extra)))+" -1 "+" ".join(str(act(g,z)) for w in wit for z in w)))
f=tempfile.NamedTemporaryFile("w",delete=False,dir=os.environ.get("TMPDIR")); f.write("\n".join(t[2] for t in tests)+"\n"); f.close()
out=subprocess.run([B,str(T),"plant",f.name],capture_output=True,text=True).stdout; cur=[]; res=[]; nodes=0
for l in out.split("\n"):
    if l.startswith("SET"): cur.append(sorted(int(a.split(",")[0])*n+int(a.split(",")[1]) for a in l[4:].replace("(","").replace(")","").split()))
    elif l.startswith("plant"): res.append(cur); cur=[]; nodes+=int(l.split()[-1])
ok=sum(1 for t,r in zip(tests,res) if t[1] in r); os.unlink(f.name)
print(f"{'PASS' if ok==len(tests)==len(res) and tests and not nocase else 'FAIL'} hidden-set n={n} T={T}: found {ok} of {len(tests)} (sets {len(sets)}, with exemptions {exempted}, without a live case {nocase}, extra cells {keep}, positions {nodes}){' '+[l for l in out.split(chr(10)) if 'BUG' in l][0] if 'BUG' in out else ''}")

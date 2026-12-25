# lookset.py N FILE : what is wrong with each near-miss set? lists its bad quadruples and checks the two rules the search relies on for rows and columns
import sys,itertools
n=int(sys.argv[1])
def on(q):
    (ax,ay),(bx,by),(cx,cy),(dx,dy)=q; ax-=dx;ay-=dy;bx-=dx;by-=dy;cx-=dx;cy-=dy
    return (ax*ax+ay*ay)*(bx*cy-cx*by)-(bx*bx+by*by)*(ax*cy-cx*ay)+(cx*cx+cy*cy)*(ax*by-bx*ay)==0
for l in open(sys.argv[2]):
    P=[divmod(int(z),n) for z in l.split()]
    if not P: continue
    bad=[q for q in itertools.combinations(P,4) if on(q)]; msg=[]
    for d in (0,1):
        ln={}
        for p in P: ln.setdefault(p[d],[]).append(p[1-d])
        m=max(map(len,ln.values())); s=[a+b for v in ln.values() for a,b in itertools.combinations(v,2)]
        msg.append(f"{'rows' if d==0 else 'cols'}: max {m}, repeated midpoints {len(s)-len(set(s))}")
    print(len(P),"points;",len(bad),"bad;","; ".join(msg),"; bad quadruples",bad)

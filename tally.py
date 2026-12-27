# tally.py N T : checks that every live case is finished exactly once (all parts present, none twice) and adds up the result files
import sys,os,glob,re,collections; V=os.environ.get('V',''); N,T=sys.argv[1:3]; D=f"work/{V}n{N}_{T}"; live=int(sys.argv[3]) if len(sys.argv)>3 else None
parts=collections.defaultdict(dict); found=nodes=0; secs=0.0; bad=[]; sets=[]
for f in glob.glob(D+"/res/*.txt"):
    L=open(f).read().split("\n"); r=[l for l in L if l.startswith("part ")]; sets+=[l for l in L if l.startswith("SET")]
    m=re.fullmatch(r"part (\d+) (\d+)/(\d+) orbits \d+ \d+ found (\d+) nodes (\d+) secs ([\d.]+) done",r[0]) if len(r)==1 else None
    if not m: bad.append(f); continue
    i,a,b,fo,no=map(int,m.groups()[:5]); 
    if a in parts[i] or (parts[i] and next(iter(parts[i].values()))!=b): bad.append(f)
    parts[i][a]=b; found+=fo; nodes+=no; secs+=float(m.group(6))
full=[i for i,p in parts.items() if set(p)==set(range(next(iter(p.values()))))]
ids=set(int(l.split()[0]) for l in open(D+"/list.txt")); n=len(ids); assert ids==set(range(n)) and (live is None or live==n),"case list is not complete"
ok=not bad and set(full)==ids and len(sets)==found
print(f"{V}n={N} T={T}: cases finished {len(set(full)&ids)}/{n}, sets found {found}, nodes {nodes}, core-hours {secs/3600:.2f}, bad files {len(bad)} -> {'COMPLETE' if ok else 'NOT COMPLETE'}"); [print(s) for s in sets[:5]]; sys.exit(0 if ok else 1)

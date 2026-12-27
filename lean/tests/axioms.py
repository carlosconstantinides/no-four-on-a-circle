# axioms.py FILE M : the final theorem may depend on Lean's three standard axioms, on one evaluation for each of the M shares and on the three table checks, and on nothing else
import re,sys; t=open(sys.argv[1]).read(); M=int(sys.argv[2]); m=re.search(r"'Circ\.a11' depends on axioms: \[(.*?)\]",t,re.S); a=[x.strip() for x in m[1].split(",")] if m else []
std={"propext","Classical.choice","Quot.sound"}; want={f"Circ.Run.s{k}" for k in range(M)}|{"Circ.table1","Circ.table2","Circ.table3"}; got=[]; odd=[]
for x in a:
    n=re.fullmatch(r"(.+)\._native\.native_decide\.ax_1_\d+",x)
    if x in std: continue
    (got if n and n[1] in want else odd).append(n[1] if n else x)
ok=std<=set(a) and sorted(got)==sorted(want) and not odd and "IsMax 11 21" in t
print(f"{'PASS' if ok else 'FAIL'} final theorem Circ.a11 : IsMax 11 21 uses the {len(std&set(a))} standard axioms and {len(got)} evaluated facts ({len(want)} expected), others: {odd[:3]}"); sys.exit(0 if ok else 1)

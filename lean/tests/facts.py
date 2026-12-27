# facts.py FILE : reads the axioms that nanoda prints for the complete theorem. Besides the three standard ones there must be exactly these 403:
# "share 22 400 4 K evaluates to true" for K = 0..399, and the same for the three table checks. Nothing else may be assumed.
import re,sys
t=open(sys.argv[1]).read(); A={}
for b in re.split(r"\n\s*\n",t):
    m=re.match(r"\s*axiom (\S+?)(?:\.\{u\})? ?((?:\{.*?\} )*):(.*)",b,re.S)
    if m: A[m[1]]=" ".join(m[3].split())
n="._native.native_decide.ax_1_1"; T="Eq (Decidable.decide (Eq ({}) Bool.true)) Bool.true"
want={f"Circ.Run.s{k}{n}":T.format(f"Circ.share (OfNat.ofNat 22) (OfNat.ofNat 400) (OfNat.ofNat 4) (OfNat.ofNat {k})") for k in range(400)}
want.update({"Circ.table1"+n:T.format("Circ.okInf Circ.mkTab"),"Circ.table2"+n:T.format("Circ.okTab Circ.mkTab"),"Circ.table3"+n:"Eq (Decidable.decide (Eq Circ.okInit Bool.true)) Bool.true"})
std={"propext","Classical.choice","Quot.sound"}; right=sum(A.get(k)==v for k,v in want.items()); other=set(A)-set(want)-std
ok=right==403 and not other and std<=set(A); print(f"{'PASS' if ok else 'FAIL'} the evaluated facts: {right} of 403 say exactly that a share or a table check is true, other axioms: {sorted(other)[:3]}"); sys.exit(0 if ok else 1)

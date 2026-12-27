# tally2.py N T : every share present once, all shares numbered the same number of subtrees, and the subtrees done add up to that number
import sys,re,os; V=os.environ.get('V',''); N,T=sys.argv[1:3]; D=f"work2/{V}n{N}_{T}"; M=int(open(D+"/shares.txt").read()); nums=set(); cases=set(); done=found=steps=0; secs=0; have=0; bad=0; sets=0
for r in range(M):
    f=f"{D}/res/{r}.txt"
    if not os.path.exists(f): continue
    t=open(f).read(); m=re.search(rf"^share {r}/{M} n={N} T={T} shapes \d+ cases (\d+) subtrees (\d+) done (\d+) found (\d+) steps (\d+) secs ([\d.]+) end$",t,re.M)
    if not m: bad+=1; continue
    have+=1; cases.add(m[1]); nums.add(m[2]); done+=int(m[3]); found+=int(m[4]); steps+=int(m[5]); secs+=float(m[6]); sets+=sum(l.startswith("set ") for l in t.split("\n"))
ok=have==M and not bad and len(nums)==len(cases)==1 and done==int(min(nums)) and sets==found
print(f"program 2 {V}n={N} T={T}: shares {have}/{M}, subtrees done {done} of {'/'.join(sorted(nums))}, cases {'/'.join(sorted(cases))}, sets found {found}, steps {steps}, core-hours {secs/3600:.2f}, bad files {bad} -> {'COMPLETE' if ok else 'NOT COMPLETE'}"); sys.exit(0 if ok else 1)

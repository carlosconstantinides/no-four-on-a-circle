# Checks the log of program 3: every case 0..6055 finished exactly once, no set found.  usage: python3 tally.py [CASES] [FILES...]
import re,sys,glob
want=int(sys.argv[1]) if len(sys.argv)>1 else 6056
files=sys.argv[2:] or sorted(glob.glob('n11_22_*.log'))
seen={}; nodes=secs=found=bad=0
for f in files:
    for l in open(f):
        m=re.fullmatch(r'case (\d+) found (\d+) nodes (\d+) secs ([\d.]+) end\n',l)
        if not m: bad+=1; continue
        i=int(m[1]); seen[i]=seen.get(i,0)+1; found+=int(m[2]); nodes+=int(m[3]); secs+=float(m[4])
missing=[i for i in range(want) if i not in seen]; twice=[i for i,k in seen.items() if k>1]; extra=[i for i in seen if i>=want]
ok=not(missing or twice or extra or bad or found)
print(f'{len(seen)} of {want} cases, {len(missing)} missing, {len(twice)} repeated, {bad} unreadable lines, sets found {found}, {nodes:,} positions, {secs/3600:.2f} core-hours -> {"OK" if ok else "NOT COMPLETE"}')
sys.exit(0 if ok else 1)

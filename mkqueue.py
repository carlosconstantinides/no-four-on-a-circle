# mkqueue.py N T UNIT : estimated case sizes (work/nN_T/list.txt) -> work units of at most about UNIT positions, largest first
import sys,os; V=os.environ.get('V',''); N,T,U=sys.argv[1],sys.argv[2],float(sys.argv[3]); D=f"work/{V}n{N}_{T}"; q=[]
for l in open(D+"/list.txt"):
    i,s=l.split(); m=max(1,min(400,int(float(s)/U)+1)); q+=[(-float(s)/m,int(i),r,m) for r in range(m)]
q.sort(); open(D+"/queue.txt","w").write("".join(f"{i} {r} {m}\n" for _,i,r,m in q)); print(len(q),"units")

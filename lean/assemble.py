# assemble.py M D : writes build/Main.lean, the final theorem from the M shares
import sys; M,D=int(sys.argv[1]),int(sys.argv[2]); B=20; o=["import Circ.Final"]+[f"import run_{M}.S{k}" for k in range(M)]
o+=["","namespace Circ","","/-! The three checks of the tables -/","theorem table1 : okInf mkTab = true := by native_decide","theorem table2 : okTab mkTab = true := by native_decide","theorem table3 : okInit = true := by native_decide","","/-! All shares -/"]
for b in range(0,M,B):
    o+=[f"theorem block{b//B} : ∀ i < {min(B,M-b)}, share 22 {M} {D} ({b} + i) = true","  | "+"\n  | ".join([f"{i}, _ => Run.s{b+i}" for i in range(min(B,M-b))]+[f"_ + {min(B,M-b)}, h => absurd h (by omega)"])]
o+=["",f"theorem all_shares : ∀ k < {M}, share 22 {M} {D} k = true := by","  intro k hk"]
for b in range(0,M,B): o+=[f"  by_cases h{b//B} : k < {b+B}",f"  · have := block{b//B} (k - {b}) (by omega); rwa [show {b} + (k - {b}) = k by omega] at this"]
o+=["  omega","","/-- **a(11) = 21** (OEIS A395821): 21 points fit into the 11 x 11 grid with no four on a common circle or line, and 22 do not. -/",
f"theorem a11 : IsMax 11 21 := max_of_shares table1 table2 table3 (M := {M}) (d := {D}) (by decide) all_shares","","end Circ"]
open("build/Main.lean","w").write("\n".join(o)+"\n")

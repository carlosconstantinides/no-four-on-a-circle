import Circ.Final
/-! Test program, not part of the proof. For a set of cells it follows the branches of the search and prints the share that must find the set. -/
open Circ
/-- the share in which a set `S` lies, for a set that contains `rep i` and no cell of a smaller class -/
def follow (t : Tab) (T M : UInt64) (d : Nat) (S : List Nat) : Nat → St → UInt32 → Option Nat
  | 0, _, _ => none
  | n + 1, s, l =>
    if s.pts.length = d then some (s.hash % M).toNat
    else
      let f := s.free l
      if f = 0 then (let l' := pick t T s; if l' = 63 then none else follow t T M d S n s l')
      else
        let p := cellOf l f.log2
        if p.toNat ∈ S then follow t T M d S n (s.take t p) l else follow t T M d S n (s.drop p) l
def main (args : List String) : IO Unit := do
  let T := (args[0]!).toNat!.toUInt64; let M := (args[1]!).toNat!.toUInt64; let d := (args[2]!).toNat!
  let L ← (← IO.getStdin).readToEnd
  for l in L.splitOn "\n" do
    let S := (l.splitOn " ").filterMap String.toNat?
    if S.length > 0 then
      let i := S.foldl (fun m q => min m (cls q)) 10
      -- one orientation that contains the representative
      let g := (List.range 8).find? fun g => (S.map (sym g)).contains (rep i)
      let S' := S.map (sym (g.getD 0))
      match follow mkTab T M d S' 1000 ((init i).take mkTab (UInt32.ofNat (rep i))) 0 with
      | some k => IO.println s!"{k}"
      | none => IO.println "no share"

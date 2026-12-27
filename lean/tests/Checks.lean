import Circ.Search
open Circ
def main (args : List String) : IO Unit := do
  let m0 ← IO.monoMsNow
  let t := mkTab
  IO.println s!"shapes {t.msk.size / 4 - 1}"
  let m1 ← IO.monoMsNow
  IO.println s!"okInf {okInf t}"
  let m2 ← IO.monoMsNow
  IO.println s!"okInit {okInit}"
  IO.println s!"okTab {okTab t}"
  let m3 ← IO.monoMsNow
  IO.println s!"table {m1-m0} ms, okInf {m2-m1} ms, rest {m3-m2} ms"
  if args.length ≥ 4 then
    let T := (args[0]!).toNat!; let M := (args[1]!).toNat!; let d := (args[2]!).toNat!
    for a in args.drop 3 do
      let x ← IO.monoMsNow
      IO.println s!"share {a} of {M}, T {T}, depth {d}: {share T.toUInt64 M.toUInt64 d a.toNat!}"
      let y ← IO.monoMsNow
      IO.println s!"  {y-x} ms"
      (← IO.getStdout).flush

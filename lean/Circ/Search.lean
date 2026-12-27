/-!
# The search (n = 11)

Cells are numbers `q = 11 x + y < 121`. A set of cells is two 64-bit words: bits 0..62 of the
first word are cells 0..62, bits 0..57 of the second are cells 63..120. Every state holds the
set twice, by rows and by columns (cell `11 y + x`).

Nothing in this file has to be trusted; `Sound.lean` proves what a result `true` means.
-/

namespace Circ

/-! ## Cells and determinants -/

def cx (q : Nat) : Int := ((q / 11 : Nat) : Int)
def cy (q : Nat) : Int := ((q % 11 : Nat) : Int)

/-- The 4 x 4 determinant with rows `(x, y, x² + y², 1)`, up to sign. -/
def D (x1 y1 x2 y2 x3 y3 x4 y4 : Int) : Int :=
  (x2 - x1) * ((y3 - y1) * (x4 * x4 + y4 * y4 - (x1 * x1 + y1 * y1)) - (x3 * x3 + y3 * y3 - (x1 * x1 + y1 * y1)) * (y4 - y1))
  - (y2 - y1) * ((x3 - x1) * (x4 * x4 + y4 * y4 - (x1 * x1 + y1 * y1)) - (x3 * x3 + y3 * y3 - (x1 * x1 + y1 * y1)) * (x4 - x1))
  + (x2 * x2 + y2 * y2 - (x1 * x1 + y1 * y1)) * ((x3 - x1) * (y4 - y1) - (y3 - y1) * (x4 - x1))

def detN (a b c d : Nat) : Int := D (cx a) (cy a) (cx b) (cy b) (cx c) (cy c) (cx d) (cy d)

/-- The mirror image of a cell: rows and columns exchanged. -/
def trN (q : Nat) : Nat := q % 11 * 11 + q / 11

/-- `f i` for all `i < n`. -/
def allB (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allB f n

/-- Cell `q` belongs to the pair of words. -/
def mem (w0 w1 : UInt64) (q : Nat) : Bool :=
  if q < 63 then w0.toNat.testBit q else w1.toNat.testBit (q - 63)

/-! ## Tables -/

structure Tab where
  /-- number of the circle or line through three cells, two bytes per ordered triple -/
  id  : ByteArray
  /-- four words per circle or line: its cells by rows and by columns -/
  msk : Array Nat
  /-- per row mask `m < 2048`: the sums `y₁ + y₂` as bits 0..20, then from bit 32 on
  `[|m| ≥ 1] + 16 [|m| ≥ 2] + 256 [|m| ≥ 3] + 4096 |m|` -/
  inf : Array Nat

theorem lt_of_usize {i : USize} {n : Nat} (h : i < n.toUSize) : i.toNat < n :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (by
    rw [Nat.toUSize_eq, USize.toNat_ofNat']; exact Nat.mod_le _ _)

@[inline] def rdB (b : ByteArray) (i : USize) : UInt8 :=
  if h : i < b.usize then b.uget i (lt_of_usize h) else 0

@[inline] def rdN (a : Array Nat) (i : USize) : UInt64 :=
  if h : i < a.usize then UInt64.ofNat (a.uget i (lt_of_usize h)) else 0

/-- Number of the circle or line at position `i = (121 p + a) 121 + b`, times 4. -/
@[inline] def Tab.num (t : Tab) (i : UInt32) : USize :=
  let j := i.toUSize * 2
  ((rdB t.id j).toUSize + (rdB t.id (j + 1)).toUSize * 256) * 4

@[inline] def Tab.info (t : Tab) (w : UInt64) : UInt64 := rdN t.inf (w &&& 2047).toUSize

/-! ## States -/

structure St where
  r0 : UInt64
  r1 : UInt64
  c0 : UInt64
  c1 : UInt64
  i0 : UInt64
  i1 : UInt64
  j0 : UInt64
  j1 : UInt64
  pts : List UInt32

@[inline] def bit0 (p : UInt32) : UInt64 := if p < 63 then (1 : UInt64) <<< p.toUInt64 else 0
@[inline] def bit1 (p : UInt32) : UInt64 := if p < 63 then 0 else (1 : UInt64) <<< (p - 63).toUInt64
@[inline] def tr (p : UInt32) : UInt32 := (p % 11) * 11 + p / 11

/-- End of `take`: `g`, `h` are the cells forbidden by the new point, by rows and by columns. -/
@[inline] def St.finish (s : St) (p : UInt32) (g0 g1 h0 h1 : UInt64) : St :=
  let i0 := s.i0 ||| bit0 p
  let i1 := s.i1 ||| bit1 p
  let j0 := s.j0 ||| bit0 (tr p)
  let j1 := s.j1 ||| bit1 (tr p)
  { r0 := (s.r0 &&& ~~~g0) ||| i0, r1 := (s.r1 &&& ~~~g1) ||| i1,
    c0 := (s.c0 &&& ~~~h0) ||| j0, c1 := (s.c1 &&& ~~~h1) ||| j1,
    i0, i1, j0, j1, pts := p :: s.pts }

/-- Collects the cells on circles and lines through `p` and two chosen points. -/
def St.takeLoop (t : Tab) (s : St) (p : UInt32) (as bs : List UInt32) (row : UInt32)
    (g0 g1 h0 h1 : UInt64) : St :=
  match bs with
  | b :: bs' =>
    let k := t.num (row + b)
    St.takeLoop t s p as bs' row (g0 ||| rdN t.msk k) (g1 ||| rdN t.msk (k + 1))
      (h0 ||| rdN t.msk (k + 2)) (h1 ||| rdN t.msk (k + 3))
  | [] =>
    match as with
    | a :: as' => St.takeLoop t s p as' as' ((p * 121 + a) * 121) g0 g1 h0 h1
    | [] => s.finish p g0 g1 h0 h1
termination_by (as.length, bs.length)

/-- The state after choosing `p`. -/
@[inline] def St.take (t : Tab) (s : St) (p : UInt32) : St := St.takeLoop t s p s.pts [] 0 0 0 0 0

/-- The state after excluding `p`. -/
@[inline] def St.drop (s : St) (p : UInt32) : St :=
  { s with r0 := s.r0 &&& ~~~(bit0 p), r1 := s.r1 &&& ~~~(bit1 p),
           c0 := s.c0 &&& ~~~(bit0 (tr p)), c1 := s.c1 &&& ~~~(bit1 (tr p)) }

/-! ## The bound -/

structure Sides where
  n1 : UInt64
  n2 : UInt64
  n3 : UInt64
  P  : UInt64

/-- Largest total: `n₁ + max {u + v : u ≤ n₂, v ≤ n₃, u + 2 v ≤ P}`. -/
@[inline] def most (n1 n2 n3 P : UInt64) : UInt64 :=
  let u := if n2 < P then n2 else P
  let v := (P - u) >>> 1
  n1 + u + (if v < n3 then v else n3)

@[inline] def Tab.sum11 (t : Tab) (w0 w1 : UInt64) (k : UInt64 → UInt64 → α) : α :=
  let a0 := t.info w0
  let a1 := t.info (w0 >>> 11)
  let a2 := t.info (w0 >>> 22)
  let a3 := t.info (w0 >>> 33)
  let a4 := t.info (w0 >>> 44)
  let a5 := t.info ((w0 >>> 55) ||| (w1 <<< 8))
  let a6 := t.info (w1 >>> 3)
  let a7 := t.info (w1 >>> 14)
  let a8 := t.info (w1 >>> 25)
  let a9 := t.info (w1 >>> 36)
  let a10 := t.info (w1 >>> 47)
  k (a0 ||| a1 ||| a2 ||| a3 ||| a4 ||| a5 ||| a6 ||| a7 ||| a8 ||| a9 ||| a10)
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10)

/-- Number of the values `y₁ + y₂` in the or-ed table entries. -/
@[inline] def Tab.pairs (t : Tab) (o : UInt64) : UInt64 :=
  (t.info o >>> 44) + (t.info ((o >>> 11) &&& 1023) >>> 44)

/-- Can the cells of `w` still hold `T` points, as far as one direction can tell? -/
@[inline] def Tab.side (t : Tab) (T w0 w1 : UInt64) : Bool :=
  t.sum11 w0 w1 fun o a =>
    T ≤ most ((a >>> 32) &&& 15) ((a >>> 36) &&& 15) ((a >>> 40) &&& 15) (t.pairs o)

def St.feas (t : Tab) (T : UInt64) (s : St) : Bool := t.side T s.r0 s.r1 && t.side T s.c0 s.c1

/-! ## Choice of the next line. Affects the speed only, nothing is proved about it. -/

@[inline] def rowOf (w0 w1 : UInt64) (l : UInt32) : UInt64 :=
  if l < 5 then (w0 >>> (l * 11).toUInt64) &&& 2047
  else if l = 5 then ((w0 >>> 55) ||| (w1 <<< 8)) &&& 2047
  else (w1 >>> (l * 11 - 63).toUInt64) &&& 2047

@[inline] def cntOf (t : Tab) (m : UInt64) : UInt64 := t.info m >>> 44

/-- Number of possible contents of a line with `f` free cells and `c` points, given which totals are still enough. -/
@[inline] def score (T n1 n2 n3 P f c : UInt64) : UInt64 :=
  let cap := f + c
  let o1 := f
  let o2 := (f * (f - 1)) >>> 1
  let o3 := (f * (f - 1) * (f - 2)) / 6
  let e2 := if cap ≥ 3 then T ≤ most n1 n2 (n3 - 1) P else true       -- content with 2 points allowed
  let e1 := if cap ≥ 2 then T ≤ most n1 (n2 - 1) (if cap ≥ 3 then n3 - 1 else n3) P else true
  let e0 := T ≤ most (n1 - 1) (if cap ≥ 2 then n2 - 1 else n2) (if cap ≥ 3 then n3 - 1 else n3) P
  if c = 0 then
    (if cap ≥ 3 then o3 else 0) + (if cap ≥ 2 && e2 then o2 else 0) + (if e2 && e1 then o1 else 0) + (if e2 && e1 && e0 then 1 else 0)
  else if c = 1 then (if cap ≥ 3 then o2 else 0) + (if e2 then o1 else 0) + (if e2 && e1 then 1 else 0)
  else o1 + (if e2 then 1 else 0)

def pickLoop (t : Tab) (T n1 n2 n3 P w0 w1 i0 i1 : UInt64) (off : UInt32) : Nat → UInt32 → UInt64 → UInt32 → UInt64
  | 0, _, best, bl => best * 64 + bl.toUInt64
  | k + 1, l, best, bl =>
    let i := rowOf i0 i1 l
    let f := cntOf t (rowOf w0 w1 l &&& ~~~i)
    if f = 0 then pickLoop t T n1 n2 n3 P w0 w1 i0 i1 off k (l + 1) best bl
    else
      let v := score T n1 n2 n3 P f (cntOf t i)
      if v < best then pickLoop t T n1 n2 n3 P w0 w1 i0 i1 off k (l + 1) v (l + off)
      else pickLoop t T n1 n2 n3 P w0 w1 i0 i1 off k (l + 1) best bl

/-- 0..10 a row, 11..21 a column, 63 no free cell left. -/
def pick (t : Tab) (T : UInt64) (s : St) : UInt32 :=
  let a := t.sum11 s.r0 s.r1 fun o a =>
    pickLoop t T ((a >>> 32) &&& 15) ((a >>> 36) &&& 15) ((a >>> 40) &&& 15) (t.pairs o) s.r0 s.r1 s.i0 s.i1 0 11 0 100000 63
  let b := t.sum11 s.c0 s.c1 fun o b =>
    pickLoop t T ((b >>> 32) &&& 15) ((b >>> 36) &&& 15) ((b >>> 40) &&& 15) (t.pairs o) s.c0 s.c1 s.j0 s.j1 11 11 0 (a >>> 6) (a &&& 63).toUInt32
  (b &&& 63).toUInt32

/-- Free cells of a line. -/
@[inline] def St.free (s : St) (l : UInt32) : UInt64 :=
  if l < 11 then rowOf s.r0 s.r1 l &&& ~~~(rowOf s.i0 s.i1 l)
  else rowOf s.c0 s.c1 (l - 11) &&& ~~~(rowOf s.j0 s.j1 (l - 11))

@[inline] def cellOf (l : UInt32) (y : UInt64) : UInt32 :=
  if l < 11 then l * 11 + y.toUInt32 else y.toUInt32 * 11 + (l - 11)

/-! ## The search. `true` means: no valid set with `T` points fits the state. -/

def srch (t : Tab) (T : UInt64) : Nat → St → UInt32 → Bool
  | 0, _, _ => false
  | n + 1, s, l =>
    let f := s.free l
    if f = 0 then
      let l' := pick t T s
      if l' = 63 then false else srch t T n s l'
    else
      let p := cellOf l f.log2
      if p < 121 then
        let u := s.take t p
        if (if u.feas t T then srch t T n u l else true) then
          let d := s.drop p
          if d.feas t T then srch t T n d l else true
        else false
      else false

/-- Any number that spreads the subtrees evenly over the shares. Affects the running time only. -/
def St.hash (s : St) : UInt64 :=
  let h : UInt64 := s.pts.foldl (fun (h : UInt64) (p : UInt32) => (h ^^^ p.toUInt64) * 0x9E3779B97F4A7C15) 1
  ((h ^^^ (h >>> 29)) * 0xBF58476D1CE4E5B9) >>> 33

/-- Share `k` of `M`: like `srch`, but of the states with `d` chosen points only those with
`hash mod M = k` are searched. -/
def srchP (t : Tab) (T M k : UInt64) (d : Nat) : Nat → St → UInt32 → Bool
  | 0, _, _ => false
  | n + 1, s, l =>
    if s.pts.length = d then
      if s.hash % M = k then srch t T n s l else true
    else
      let f := s.free l
      if f = 0 then
        let l' := pick t T s
        if l' = 63 then false else srchP t T M k d n s l'
      else
        let p := cellOf l f.log2
        if p < 121 then
          let u := s.take t p
          if (if u.feas t T then srchP t T M k d n u l else true) then
            let e := s.drop p
            if e.feas t T then srchP t T M k d n e l else true
          else false
        else false

/-! ## Building the tables. Nothing is proved about this; the result is checked. -/

def mkTab : Tab := Id.run do
  let mut id := ByteArray.mk (Array.replicate (2 * 121 * 121 * 121) 0)
  let mut seen := ByteArray.mk (Array.replicate (121 * 121 * 121) 0)
  let mut msk : Array Nat := #[0, 0, 0, 0]
  for a in [0:121] do
    for b in [a+1:121] do
      for c in [b+1:121] do
        if seen.get! ((a * 121 + b) * 121 + c) == 0 then
          let mut o : Array Nat := #[]
          for q in [0:121] do
            if detN a b c q == 0 then o := o.push q
          if o.size > 3 then
            let k := msk.size / 4
            let mut r0 := 0; let mut r1 := 0; let mut c0 := 0; let mut c1 := 0
            for q in o do
              if q < 63 then r0 := r0 + 2 ^ q else r1 := r1 + 2 ^ (q - 63)
              let z := q % 11 * 11 + q / 11
              if z < 63 then c0 := c0 + 2 ^ z else c1 := c1 + 2 ^ (z - 63)
            msk := (((msk.push r0).push r1).push c0).push c1
            for i in o do
              for j in o do
                for l in o do
                  if i != j && j != l && i != l then
                    let e := (i * 121 + j) * 121 + l
                    seen := seen.set! e 1
                    id := (id.set! (2 * e) (UInt8.ofNat (k % 256))).set! (2 * e + 1) (UInt8.ofNat (k / 256))
  let mut inf : Array Nat := #[]
  for m in [0:2048] do
    let mut s := 0
    let mut k := 0
    for y in [0:11] do
      if m.testBit y then
        k := k + 1
        for z in [0:y] do
          if m.testBit z then s := s ||| 2 ^ (y + z)
    inf := inf.push (s + 2 ^ 32 * ((if k ≥ 1 then 1 else 0) + 16 * (if k ≥ 2 then 1 else 0) + 256 * (if k ≥ 3 then 1 else 0) + 4096 * k))
  return { id, msk, inf }

/-! ## Checks of the tables -/

/-- All cells in the two words (`tr`: in the columnwise order) lie on a circle or line with three different cells `p, a, b`. -/
def okMask (p a b : Nat) (w0 w1 : UInt64) (tr : Bool) : Bool :=
  allB (fun q => !(mem w0 w1 (if tr then trN q else q)) ||
    (p != a && p != b && a != b && detN p a b q == 0)) 121

def okTab (t : Tab) : Bool :=
  allB (fun p => allB (fun a => allB (fun b =>
    let k := t.num (UInt32.ofNat ((p * 121 + a) * 121 + b))
    okMask p a b (rdN t.msk k) (rdN t.msk (k + 1)) false &&
    okMask p a b (rdN t.msk (k + 2)) (rdN t.msk (k + 3)) true) 121) 121) 121

/-- Number of the bits 0..10. -/
def bits (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bits m n + (if m.testBit n then 1 else 0)

def ind (k c : Nat) : Nat := if k ≤ c then 1 else 0

def okInf (t : Tab) : Bool :=
  allB (fun m =>
    let i := (t.info (UInt64.ofNat m)).toNat
    let c := bits m 11
    decide (i % 2 ^ 32 < 2 ^ 21) &&
    decide (i / 2 ^ 32 = ind 1 c + 16 * ind 2 c + 256 * ind 3 c + 4096 * c) &&
    allB (fun z => allB (fun y => !(m.testBit y && m.testBit z) || i.testBit (y + z)) z) 11) 2048

/-! ## Cases by symmetry -/

/-- Class of a cell: 0..9 for the orbits of 8 cells, the most central first; 10 for the cells on a
mirror line of the square. -/
def cls (q : Nat) : Nat := #[
  10, 9, 8, 7, 6,10, 6, 7, 8, 9,10,
   9,10, 5, 4, 3,10, 3, 4, 5,10, 9,
   8, 5,10, 2, 1,10, 1, 2,10, 5, 8,
   7, 4, 2,10, 0,10, 0,10, 2, 4, 7,
   6, 3, 1, 0,10,10,10, 0, 1, 3, 6,
  10,10,10,10,10,10,10,10,10,10,10,
   6, 3, 1, 0,10,10,10, 0, 1, 3, 6,
   7, 4, 2,10, 0,10, 0,10, 2, 4, 7,
   8, 5,10, 2, 1,10, 1, 2,10, 5, 8,
   9,10, 5, 4, 3,10, 3, 4, 5,10, 9,
  10, 9, 8, 7, 6,10, 6, 7, 8, 9,10].getD q 10

/-- One cell of each class 0..9. -/
def rep (i : Nat) : Nat := #[37, 26, 25, 15, 14, 13, 4, 3, 2, 1].getD i 0

/-- The state in which exactly the cells of the classes `≥ i` are free. -/
def init (i : Nat) : St :=
  (List.range 121).foldl (fun s q =>
    if i ≤ cls q then
      let p := UInt32.ofNat q
      { s with r0 := s.r0 ||| bit0 p, r1 := s.r1 ||| bit1 p, c0 := s.c0 ||| bit0 (tr p), c1 := s.c1 ||| bit1 (tr p) }
    else s) ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩

def okInit : Bool :=
  allB (fun i => (init i).pts.isEmpty && allB (fun q => !(decide (i ≤ cls q)) ||
    (mem (init i).r0 (init i).r1 q && mem (init i).c0 (init i).c1 (trN q))) 121) 11

/-! ## The run -/

/-- Share `k` of `M` of the whole search for `T` points. -/
def share (T M : UInt64) (d : Nat) (k : Nat) : Bool :=
  allB (fun i => srchP mkTab T M (UInt64.ofNat k) d 1000 ((init i).take mkTab (UInt32.ofNat (rep i))) 0) 10
  && srchP mkTab T M (UInt64.ofNat k) d 1000 (init 10) 0

end Circ

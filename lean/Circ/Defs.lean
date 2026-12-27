/-!
# Definitions used in the statement

This is the only file a reader has to trust in order to know WHAT is proved.
Core Lean 4 only, no Mathlib.
-/

namespace Circ

/-- A point of the integer lattice. -/
structure Pt where
  x : Int
  y : Int
deriving DecidableEq, Repr

/-- `p` satisfies the equation `A (x² + y²) + B x + C y + D = 0`. -/
def OnCurve (A B C D : Int) (p : Pt) : Prop :=
  A * (p.x * p.x + p.y * p.y) + B * p.x + C * p.y + D = 0

/-- Four points lie on a common circle or line: one equation
`A (x² + y²) + B x + C y + D = 0` with `(A, B, C) ≠ (0, 0, 0)` holds for all four.
(`A = 0` gives the lines, `A ≠ 0` the circles.) -/
def Concyclic (a b c d : Pt) : Prop :=
  ∃ A B C D : Int, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
    OnCurve A B C D a ∧ OnCurve A B C D b ∧ OnCurve A B C D c ∧ OnCurve A B C D d

/-- `p` lies in the grid `{0, ..., n-1}²`. -/
def InGrid (n : Nat) (p : Pt) : Prop := 0 ≤ p.x ∧ p.x < n ∧ 0 ≤ p.y ∧ p.y < n

/-- A finite set of grid points, given as a list without repetitions, no four of
which lie on a common circle or line. -/
structure Valid (n : Nat) (S : List Pt) : Prop where
  nodup  : S.Nodup
  inGrid : ∀ p ∈ S, InGrid n p
  noFour : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ¬ Concyclic a b c d

/-- `IsMax n m` says `a(n) = m` for OEIS A395821: there is a valid set of `m` points
in the `n x n` grid, and no valid set has more. -/
def IsMax (n m : Nat) : Prop :=
  (∃ S, Valid n S ∧ S.length = m) ∧ (∀ S, Valid n S → S.length ≤ m)

end Circ

# Why the searches miss nothing

A *valid set* is a set of points of the grid {0,…,n−1}² with no four on a common circle and no four on a common line. We ask whether a valid set with T points exists. Points are written (x, y); x is the row, y the column.

## 1. The test for four points

Map (x, y) to (x, y, x² + y²). Every circle and every line of the plane has an equation a(x² + y²) + bx + cy + d = 0 with (a, b, c) ≠ 0, and every such equation describes a circle, a line, a point or nothing. So four different grid points lie on a common circle or line exactly when their images lie on a common plane, that is, when the 4 × 4 determinant with rows (x, y, x² + y², 1) is zero.

Program 1 uses this test in 16-bit arithmetic. That is exact because the largest determinant is 5000 for n = 11 and 7260 for n = 12, far below 2¹⁶; `selftest` checks this over all quadruples. Program 2 does not use determinants. It computes the centre of the circle through three points as an exact fraction and compares squared distances.

## 2. Pairs in rows (Thiele's argument)

**Lemma 1.** Let {(x, y₁), (x, y₂)} and {(x′, y₁′), (x′, y₂′)} be two different pairs of points of a valid set, each inside one row. Then y₁ + y₂ ≠ y₁′ + y₂′.

*Proof.* Suppose the sums are equal. If x = x′, the two pairs share no point, because a shared point would force the other points to agree. So one row holds four points. If x ≠ x′, all four points are mirrored in pairs by the line y = (y₁ + y₂)/2. They form a rectangle or an isosceles trapezium, which has a circumcircle. ∎

A row holds at most 3 points of a valid set. The same statements hold for columns.

## 3. The bound

During the search, S₀ is the set of points already chosen and F the set of free cells: cells that may still be used. We look for valid sets S with S₀ ⊆ S ⊆ S₀ ∪ F. For a row ℓ let c = |S₀ ∩ ℓ| and cap = min(3, c + |F ∩ ℓ|). Let

- a₀ = number of rows with c = 0 and cap ≥ 1,
- a₁ = number of rows with c ≤ 1 and cap ≥ 2,
- a₂ = number of rows with c ≤ 2 and cap ≥ 3,
- R = number of values y₁ + y₂ that occur for some pair of cells of S₀ ∪ F in one row, but for no pair of S₀.

**Lemma 2.** |S| − |S₀| ≤ a₀ + max{u + v : 0 ≤ u ≤ a₁, 0 ≤ v ≤ a₂, u + 2v ≤ R}. The maximum is reached by taking u as large as possible first.

*Proof.* Let r = |S ∩ ℓ|. Going from c to r points in row ℓ adds [c < 1 ≤ r] + [c < 2 ≤ r] + [c < 3 ≤ r] points and C(r,2) − C(c,2) = [c < 2 ≤ r] + 2[c < 3 ≤ r] pairs. Sum over all rows, and let u and v be the sums of the second and third terms. By Lemma 1 all new pairs have different values y₁ + y₂, and none of these values is used by a pair of S₀, so u + 2v ≤ R. A unit of u costs one value and a unit of v costs two, so u goes first. ∎

Program 2 uses a simpler form that ignores S₀: with n₁, n₂, n₃ = number of rows with cap ≥ 1, 2, 3 and P = number of values y₁ + y₂ that occur in S₀ ∪ F at all, |S| ≤ n₁ + max{u + v : u ≤ n₂, v ≤ n₃, u + 2v ≤ P}. The proof is the same with c = 0.

## 4. Branching

If the bound is below T for the rows or for the columns, there is no S and the branch ends.

**Program 1.** Take a row or column ℓ with f > 0 free cells. Let q be the smallest number such that the bound still reaches T when ℓ gets at most q further points. Then S has at least q further points in ℓ.

- If q ≥ 1, the first further point of S in ℓ, in a fixed order of the free cells, is one of the first f − q + 1 free cells. We try each of them, and remove it from F after it has been tried.
- If q = 0, we try all f free cells in the same way. What remains is the case that ℓ gets no further point: all its free cells are gone, and the search goes on with another line.

**Program 2** takes one row or column and runs through all its possible contents of 0 to 3 points, in increasing order of cells. Then the line is closed.

When a point p is added, every free cell that lies on a circle or line with p and two chosen points is removed from F. No valid S contains such a cell. So every free cell can always be added without breaking the rule, and a set that reaches T points is valid. Which line is taken affects the running time only.

## 5. Symmetry

The square has 8 symmetries, and they map valid sets to valid sets. Order the orbits of the cells as O₁, O₂, … and pick rᵢ ∈ Oᵢ. Let i be the first index with S ∩ Oᵢ ≠ ∅. Some symmetry moves a point of S ∩ Oᵢ to rᵢ. So we may assume that rᵢ ∈ S and that S avoids O₁, …, Oᵢ₋₁. The symmetries that fix rᵢ also map each of these orbits to itself, so the step can be repeated with that smaller group and the remaining cells. Program 1 does two steps. Program 2 repeats the step until only the identity is left. Each sequence of choices is a *case*. A case is dropped at once if the bound already rules it out.

## 6. What still has to be trusted

The argument above covers the method. The result also depends on the two programs being written correctly, on the compiler and on the computer. The two programs share no code and use different geometry, bounds, branching and symmetry steps, but they have the same author. `VERIFICATION.md` lists the checks that were made. For a(11) = 21 there is also a machine-checked proof in `lean/`, which does not depend on these programs or on this text.

## 7. The second problem: no isosceles trapezium (A399894)

Here four points are *bad* if they lie on a common line, or if they split into two pairs with the same perpendicular bisector. In the second case they form an isosceles trapezium or a rectangle, or they lie on a line. A set is valid if it has no four bad points. Every bad quadruple lies on a common circle or line, so this problem allows at least as many points as the first one.

**What stays the same.** The proof of Lemma 1 uses two facts: four points in one row are not allowed, and two pairs in different rows with equal sums y₁ + y₂ are not allowed, because the line y = (y₁ + y₂)/2 is the perpendicular bisector of both. Both hold here. So do the limit of 3 points per row and column, Lemma 2, the simple bound of program 2, the branching of section 4 and the symmetry argument of section 5, since the 8 symmetries of the square map lines to lines and perpendicular bisectors to perpendicular bisectors.

**What changes** is only the set of cells that are blocked by a new point p and two chosen points a, b:

- If p, a, b lie on a line, all other cells of that line are blocked.
- Otherwise a fourth cell d is bad exactly if it is the mirror image of p in the perpendicular bisector of a and b, of a in that of p and b, or of b in that of p and a. These are at most three cells.

Program 1 looks the mirror images up in a table that it computes by reflection. Program 2 gives every pair of cells the number of its perpendicular bisector, written as a reduced integer equation, and looks up which cell completes a pair with that number. The plain version applies the definition to every cell. Both programs are compiled from the same source files as for the first problem, with the option `-DIT`.

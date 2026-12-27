import Circ.Geom
import Circ.Sums

/-! # The bound of program 2 (PROOF.md, section 3), for sets of cells -/

namespace Circ

/-- A valid set of cells: no repetitions, cells below 121, no four on a common circle or line. -/
structure V (S : List Nat) : Prop where
  nodup : S.Nodup
  lt : ∀ q ∈ S, q < 121
  four : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → detN a b c d ≠ 0

theorem cx_cell {x y : Nat} (h : y < 11) : cx (11 * x + y) = x := by
  simp only [cx]; congr 1; omega
theorem cy_cell {x y : Nat} (h : y < 11) : cy (11 * x + y) = y := by
  simp only [cy]; congr 1; omega

/-- Number of points of `S` in row `x`. -/
def row (S : List Nat) (x : Nat) : Nat := sumTo (fun y => one S (11 * x + y)) 11

theorem length_le_rows {S : List Nat} (h : V S) : S.length ≤ sumTo (row S) 11 := by
  have := length_le_sumTo 121 S h.nodup h.lt
  rwa [show 121 = 11 * 11 from rfl, sumTo_grid] at this

theorem row_le_three {S : List Nat} (h : V S) (x : Nat) : row S x ≤ 3 := by
  apply Classical.byContradiction
  intro hr
  obtain ⟨y4, h4, m4, e4⟩ := sumTo_top (f := fun y => one S (11 * x + y)) (n := 11) (by simp only [row] at hr; omega)
  have l4 := one_le S (11 * x + y4)
  obtain ⟨y3, h3, m3, e3⟩ := sumTo_top (f := fun y => one S (11 * x + y)) (n := y4) (by simp only [row] at hr e4; omega)
  have l3 := one_le S (11 * x + y3)
  obtain ⟨y2, h2, m2, e2⟩ := sumTo_top (f := fun y => one S (11 * x + y)) (n := y3) (by simp only [row] at hr e4 e3; omega)
  have l2 := one_le S (11 * x + y2)
  obtain ⟨y1, h1, m1, e1⟩ := sumTo_top (f := fun y => one S (11 * x + y)) (n := y2) (by simp only [row] at hr e4 e3 e2; omega)
  refine h.four _ (one_ne.mp m1) _ (one_ne.mp m2) _ (one_ne.mp m3) _ (one_ne.mp m4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  simp only [detN, cx_cell (show y1 < 11 by omega), cx_cell (show y2 < 11 by omega),
    cx_cell (show y3 < 11 by omega), cx_cell h4]
  exact D_row _ _ _ _ _

/-- Row `x` contains two points of `S` with `y₁ + y₂ = s`. -/
def HasPair (S : List Nat) (x s : Nat) : Prop :=
  ∃ y1 y2, y1 < y2 ∧ y2 < 11 ∧ y1 + y2 = s ∧ 11 * x + y1 ∈ S ∧ 11 * x + y2 ∈ S

open Classical in
noncomputable def pr (S : List Nat) (x s : Nat) : Nat := if HasPair S x s then 1 else 0

theorem pr_le (S : List Nat) (x s : Nat) : pr S x s ≤ 1 := by simp only [pr]; split <;> omega
theorem pr_one {S : List Nat} {x s : Nat} : pr S x s = 1 ↔ HasPair S x s := by
  simp only [pr]; split <;> simp_all

/-- A row with 2 points has a pair, a row with 3 points has three pairs with different sums. -/
theorem row_pairs {S : List Nat} (h : V S) (x : Nat) :
    ind 2 (row S x) + 2 * ind 3 (row S x) ≤ sumTo (pr S x) 21 := by
  have hle := row_le_three h x
  by_cases h2 : 2 ≤ row S x
  · obtain ⟨y3, h3, m3, e3⟩ := sumTo_top (f := fun y => one S (11 * x + y)) (n := 11) (by simp only [row] at h2; omega)
    have l3 := one_le S (11 * x + y3)
    obtain ⟨y2, h2', m2, e2⟩ := sumTo_top (f := fun y => one S (11 * x + y)) (n := y3) (by simp only [row] at h2 e3; omega)
    have l2 := one_le S (11 * x + y2)
    have p23 : pr S x (y2 + y3) = 1 := pr_one.mpr ⟨y2, y3, h2', h3, rfl, one_ne.mp m2, one_ne.mp m3⟩
    by_cases h3' : 3 ≤ row S x
    · obtain ⟨y1, h1, m1, e1⟩ := sumTo_top (f := fun y => one S (11 * x + y)) (n := y2) (by simp only [row] at h3' e3 e2; omega)
      have p12 : pr S x (y1 + y2) = 1 := pr_one.mpr ⟨y1, y2, h1, by omega, rfl, one_ne.mp m1, one_ne.mp m2⟩
      have p13 : pr S x (y1 + y3) = 1 := pr_one.mpr ⟨y1, y3, by omega, h3, rfl, one_ne.mp m1, one_ne.mp m3⟩
      have := le_sum3 (f := pr S x) (n := 21) (a := y1 + y2) (b := y1 + y3) (c := y2 + y3) (by omega) (by omega) (by omega)
      simp only [ind, ite_eq_left h2, ite_eq_left h3']; omega
    · have := le_sum1 (f := pr S x) (n := 21) (a := y2 + y3) (by omega)
      simp only [ind, ite_eq_left h2, ite_eq_right h3']; omega
  · have : ¬ 3 ≤ row S x := by omega
    simp only [ind, ite_eq_right h2, ite_eq_right this]; omega

/-- **Lemma 1** for sets of cells: a sum `y₁ + y₂` occurs in at most one row. -/
theorem pair_unique {S : List Nat} (h : V S) {x x' s : Nat} (h1 : HasPair S x s) (h2 : HasPair S x' s) :
    x = x' := by
  obtain ⟨y1, y2, l1, l2, e, m1, m2⟩ := h1
  obtain ⟨z1, z2, l1', l2', e', m1', m2'⟩ := h2
  apply Classical.byContradiction
  intro hx
  refine h.four _ m1 _ m2 _ m1' _ m2' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  simp only [detN, cx_cell (show y1 < 11 by omega), cx_cell l2, cx_cell (show z1 < 11 by omega), cx_cell l2',
    cy_cell (show y1 < 11 by omega), cy_cell l2, cy_cell (show z1 < 11 by omega), cy_cell l2']
  exact D_pairs (by omega)

/-- **The bound.** `n₁, n₂, n₃`: at least the number of rows with 1, 2, 3 points of `S`.
`P`: at least the number of sums `s` with `occ s`, and `occ` covers all sums of pairs of `S` in rows. -/
theorem bound {S : List Nat} (h : V S) {n1 n2 n3 P : Nat} {occ : Nat → Bool}
    (h1 : sumTo (fun x => ind 1 (row S x)) 11 ≤ n1) (h2 : sumTo (fun x => ind 2 (row S x)) 11 ≤ n2)
    (h3 : sumTo (fun x => ind 3 (row S x)) 11 ≤ n3)
    (ho : ∀ x < 11, ∀ s, HasPair S x s → occ s = true)
    (hP : sumTo (fun s => if occ s then 1 else 0) 21 ≤ P) :
    ∃ a u v, S.length = a + u + v ∧ a ≤ n1 ∧ u ≤ n2 ∧ v ≤ n3 ∧ u + 2 * v ≤ P := by
  have hl := length_le_rows h
  have hr : sumTo (row S) 11 = sumTo (fun x => ind 1 (row S x)) 11 + sumTo (fun x => ind 2 (row S x)) 11
      + sumTo (fun x => ind 3 (row S x)) 11 := by
    rw [← sumTo_add, ← sumTo_add]
    apply sumTo_congr; intro x _
    have := row_le_three h x
    simp only [ind]; split <;> split <;> split <;> omega
  have hp : sumTo (fun x => ind 2 (row S x)) 11 + 2 * sumTo (fun x => ind 3 (row S x)) 11 ≤ P := by
    have e1 : sumTo (fun x => ind 2 (row S x)) 11 + 2 * sumTo (fun x => ind 3 (row S x)) 11
        = sumTo (fun x => ind 2 (row S x) + 2 * ind 3 (row S x)) 11 := by
      rw [sumTo_add, Nat.two_mul, ← sumTo_add]
      congr 1; apply sumTo_congr; intro x _; omega
    have e2 : sumTo (fun x => ind 2 (row S x) + 2 * ind 3 (row S x)) 11 ≤ sumTo (fun x => sumTo (pr S x) 21) 11 :=
      sumTo_le fun x _ => row_pairs h x
    have e3 : sumTo (fun x => sumTo (pr S x) 21) 11 = sumTo (fun s => sumTo (fun x => pr S x s) 11) 21 :=
      sumTo_comm (fun x s => pr S x s) 21 11
    have e4 : sumTo (fun s => sumTo (fun x => pr S x s) 11) 21 ≤ sumTo (fun s => if occ s then 1 else 0) 21 := by
      apply sumTo_le; intro s _
      by_cases hs : occ s = true
      · simp only [hs, ite_true]
        exact sumTo_le_one (fun x _ => pr_le S x s) (fun x _ x' _ a b => pair_unique h (pr_one.mp a) (pr_one.mp b))
      · have : sumTo (fun x => pr S x s) 11 ≤ sumTo (fun _ => 0) 11 := sumTo_le fun x hx => by
          have := pr_le S x s
          have : pr S x s ≠ 1 := fun a => hs (ho x hx s (pr_one.mp a))
          omega
        rw [sumTo_zero] at this; omega
    omega
  -- the length may be smaller than the sum of the three numbers; then take less
  generalize sumTo (fun x => ind 1 (row S x)) 11 = A at *
  generalize sumTo (fun x => ind 2 (row S x)) 11 = U at *
  generalize sumTo (fun x => ind 3 (row S x)) 11 = W at *
  by_cases c1 : S.length ≤ A
  · exact ⟨S.length, 0, 0, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases c2 : S.length ≤ A + U
    · exact ⟨A, S.length - A, 0, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨A, U, S.length - A - U, by omega, by omega, by omega, by omega, by omega⟩

end Circ

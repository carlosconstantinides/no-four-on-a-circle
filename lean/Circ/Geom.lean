import Circ.Defs
import Circ.Search

/-!
# Geometry

* `concyclic_iff`: four points lie on a common circle or line iff the determinant `D` of the
  search is zero.
* `D_row`: four cells of one row are on a line.
* `D_pairs`: Lemma 1. Two pairs in rows with equal sums `y₁ + y₂` lie on a circle or line.
* `D_flip`, `D_swap`: `D` and the symmetries of the square.
-/

namespace Circ

/-- A vector parallel to `q` and `r` has a normal that is orthogonal to `q` and `r`. -/
theorem normal_of_parallel {p1 p2 p3 q1 q2 q3 r1 r2 r3 : Int}
    (h0 : ¬ (p1 = 0 ∧ p2 = 0 ∧ p3 = 0))
    (_ : p1 * q2 = p2 * q1) (_ : p1 * q3 = p3 * q1) (_ : p2 * q3 = p3 * q2)
    (_ : p1 * r2 = p2 * r1) (_ : p1 * r3 = p3 * r1) (_ : p2 * r3 = p3 * r2) :
    ∃ u v w : Int, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ u * p1 + v * p2 + w * p3 = 0 ∧
      u * q1 + v * q2 + w * q3 = 0 ∧ u * r1 + v * r2 + w * r3 = 0 := by
  by_cases h : p1 = 0 ∧ p2 = 0
  · exact ⟨p3, 0, -p1, .inl (fun h3 => h0 ⟨h.1, h.2, h3⟩), by grind, by grind, by grind⟩
  · refine ⟨p2, -p1, 0, ?_, by grind, by grind, by grind⟩
    omega

/-- Three vectors with zero determinant have a common nonzero normal. -/
theorem exists_normal {p1 p2 p3 q1 q2 q3 r1 r2 r3 : Int}
    (h : p1 * (q2 * r3 - q3 * r2) - p2 * (q1 * r3 - q3 * r1) + p3 * (q1 * r2 - q2 * r1) = 0) :
    ∃ u v w : Int, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ u * p1 + v * p2 + w * p3 = 0 ∧
      u * q1 + v * q2 + w * q3 = 0 ∧ u * r1 + v * r2 + w * r3 = 0 := by
  by_cases hpq : p2 * q3 - p3 * q2 = 0 ∧ p3 * q1 - p1 * q3 = 0 ∧ p1 * q2 - p2 * q1 = 0
  · by_cases hpr : p2 * r3 - p3 * r2 = 0 ∧ p3 * r1 - p1 * r3 = 0 ∧ p1 * r2 - p2 * r1 = 0
    · by_cases hp : p1 = 0 ∧ p2 = 0 ∧ p3 = 0
      · obtain ⟨rfl, rfl, rfl⟩ := hp
        by_cases hqr : q2 * r3 - q3 * r2 = 0 ∧ q3 * r1 - q1 * r3 = 0 ∧ q1 * r2 - q2 * r1 = 0
        · by_cases hq : q1 = 0 ∧ q2 = 0 ∧ q3 = 0
          · obtain ⟨rfl, rfl, rfl⟩ := hq
            by_cases hr : r1 = 0 ∧ r2 = 0 ∧ r3 = 0
            · obtain ⟨rfl, rfl, rfl⟩ := hr
              exact ⟨1, 0, 0, by simp, by simp, by simp, by simp⟩
            · obtain ⟨u, v, w, h1, h2, _, _⟩ := normal_of_parallel (q1 := 0) (q2 := 0) (q3 := 0)
                (r1 := 0) (r2 := 0) (r3 := 0) hr (by simp) (by simp) (by simp) (by simp)
                (by simp) (by simp)
              exact ⟨u, v, w, h1, by simp, by simp, h2⟩
          · obtain ⟨u, v, w, h1, h2, h3, _⟩ := normal_of_parallel (q1 := r1) (q2 := r2) (q3 := r3)
              (r1 := 0) (r2 := 0) (r3 := 0) hq (by omega) (by omega) (by omega) (by simp)
              (by simp) (by simp)
            exact ⟨u, v, w, h1, by simp, h2, h3⟩
        · exact ⟨q2 * r3 - q3 * r2, q3 * r1 - q1 * r3, q1 * r2 - q2 * r1, by omega,
            by grind, by grind, by grind⟩
      · exact normal_of_parallel hp (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)
    · exact ⟨p2 * r3 - p3 * r2, p3 * r1 - p1 * r3, p1 * r2 - p2 * r1, by omega,
        by grind, by grind, by grind⟩
  · exact ⟨p2 * q3 - p3 * q2, p3 * q1 - p1 * q3, p1 * q2 - p2 * q1, by omega,
      by grind, by grind, by grind⟩

/-- Cramer's rule: a common nonzero normal forces the determinant to be zero. -/
theorem det_of_normal {u v w p1 p2 p3 q1 q2 q3 r1 r2 r3 : Int} (h0 : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (h1 : u * p1 + v * p2 + w * p3 = 0) (h2 : u * q1 + v * q2 + w * q3 = 0)
    (h3 : u * r1 + v * r2 + w * r3 = 0) :
    p1 * (q2 * r3 - q3 * r2) - p2 * (q1 * r3 - q3 * r1) + p3 * (q1 * r2 - q2 * r1) = 0 := by
  have eu : (p1 * (q2 * r3 - q3 * r2) - p2 * (q1 * r3 - q3 * r1) + p3 * (q1 * r2 - q2 * r1)) * u
      = (u * p1 + v * p2 + w * p3) * (q2 * r3 - q3 * r2)
        - (u * q1 + v * q2 + w * q3) * (p2 * r3 - p3 * r2)
        + (u * r1 + v * r2 + w * r3) * (p2 * q3 - p3 * q2) := by grind
  have ev : (p1 * (q2 * r3 - q3 * r2) - p2 * (q1 * r3 - q3 * r1) + p3 * (q1 * r2 - q2 * r1)) * v
      = - (u * p1 + v * p2 + w * p3) * (q1 * r3 - q3 * r1)
        + (u * q1 + v * q2 + w * q3) * (p1 * r3 - p3 * r1)
        - (u * r1 + v * r2 + w * r3) * (p1 * q3 - p3 * q1) := by grind
  have ew : (p1 * (q2 * r3 - q3 * r2) - p2 * (q1 * r3 - q3 * r1) + p3 * (q1 * r2 - q2 * r1)) * w
      = (u * p1 + v * p2 + w * p3) * (q1 * r2 - q2 * r1)
        - (u * q1 + v * q2 + w * q3) * (p1 * r2 - p2 * r1)
        + (u * r1 + v * r2 + w * r3) * (p1 * q2 - p2 * q1) := by grind
  simp only [h1, h2, h3, Int.zero_mul, Int.neg_zero, Int.sub_zero, Int.add_zero] at eu ev ew
  rcases h0 with h | h | h
  · exact (Int.mul_eq_zero.mp eu).resolve_right h
  · exact (Int.mul_eq_zero.mp ev).resolve_right h
  · exact (Int.mul_eq_zero.mp ew).resolve_right h

/-- **The test of the search is the definition**: four points lie on a common circle or line
iff the determinant is zero. -/
theorem concyclic_iff (a b c d : Pt) :
    Concyclic a b c d ↔ D a.x a.y b.x b.y c.x c.y d.x d.y = 0 := by
  constructor
  · rintro ⟨A, B, C, E, h0, ha, hb, hc, hd⟩
    simp only [OnCurve] at ha hb hc hd
    have h0' : B ≠ 0 ∨ C ≠ 0 ∨ A ≠ 0 := by omega
    exact det_of_normal (u := B) (v := C) (w := A) h0' (by grind) (by grind) (by grind)
  · intro h
    obtain ⟨B, C, A, h0, h1, h2, h3⟩ := exists_normal h
    refine ⟨A, B, C, -(A * (a.x * a.x + a.y * a.y) + B * a.x + C * a.y), by omega, ?_, ?_, ?_, ?_⟩ <;>
      simp only [OnCurve] <;> grind

/-- Four points of one row lie on a line. -/
theorem D_row (x y1 y2 y3 y4 : Int) : D x y1 x y2 x y3 x y4 = 0 := by
  simp only [D]; grind

/-- **Lemma 1**: two pairs in rows with equal sums lie on a circle or line. -/
theorem D_pairs {x x' y1 y2 z1 z2 : Int} (h : y1 + y2 = z1 + z2) :
    D x y1 x y2 x' z1 x' z2 = 0 := by
  have : z2 = y1 + y2 - z1 := by omega
  subst this; simp only [D]; grind

theorem D_flip (c x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    D (c - x1) y1 (c - x2) y2 (c - x3) y3 (c - x4) y4 = - D x1 y1 x2 y2 x3 y3 x4 y4 := by
  simp only [D]; grind

theorem D_swap (x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    D y1 x1 y2 x2 y3 x3 y4 x4 = - D x1 y1 x2 y2 x3 y3 x4 y4 := by
  simp only [D]; grind

end Circ

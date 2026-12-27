import Circ.Search

/-! # Finite sums and counting. Nothing here is about circles. -/

namespace Circ

theorem allB_iff {f : Nat → Bool} {n : Nat} : allB f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    simp only [allB, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h2 i h
      · exact h ▸ h1
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

/-- `f 0 + ... + f (n-1)` -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_le {f g : Nat → Nat} : ∀ {n}, (∀ i < n, f i ≤ g i) → sumTo f n ≤ sumTo g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (sumTo_le fun i hi => h i (by omega)) (h n (by omega))

theorem sumTo_congr {f g : Nat → Nat} : ∀ {n}, (∀ i < n, f i = g i) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by simp only [sumTo]; rw [sumTo_congr fun i hi => h i (by omega), h n (by omega)]

theorem sumTo_add (f g : Nat → Nat) : ∀ n, sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n
  | 0 => rfl
  | n + 1 => by simp only [sumTo, sumTo_add f g n]; omega

theorem sumTo_zero : ∀ n, sumTo (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp only [sumTo, sumTo_zero n]

theorem sumTo_comm (f : Nat → Nat → Nat) (m : Nat) : ∀ n,
    sumTo (fun i => sumTo (fun j => f i j) m) n = sumTo (fun j => sumTo (fun i => f i j) n) m
  | 0 => by simp only [sumTo, sumTo_zero]
  | n + 1 => by simp only [sumTo, sumTo_comm f m n, sumTo_add]

theorem sumTo_split (f : Nat → Nat) (a : Nat) : ∀ b,
    sumTo f (a + b) = sumTo f a + sumTo (fun i => f (a + i)) b
  | 0 => by simp [sumTo]
  | b + 1 => by rw [← Nat.add_assoc]; simp only [sumTo, sumTo_split f a b]; omega

theorem sumTo_grid (f : Nat → Nat) (k : Nat) : ∀ m,
    sumTo f (k * m) = sumTo (fun x => sumTo (fun y => f (k * x + y)) k) m
  | 0 => by simp [sumTo]
  | m + 1 => by rw [Nat.mul_succ, sumTo_split, sumTo_grid f k m]; rfl

theorem le_sum1 {f : Nat → Nat} : ∀ {n a}, a < n → f a ≤ sumTo f n
  | n + 1, a, h => by
    simp only [sumTo]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · have := le_sum1 (f := f) h; omega
    · subst h; omega

theorem le_sum2 {f : Nat → Nat} : ∀ {n a b}, a < b → b < n → f a + f b ≤ sumTo f n
  | n + 1, a, b, h, h' => by
    simp only [sumTo]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h' | h'
    · have := le_sum2 (f := f) h h'; omega
    · subst h'; have := le_sum1 (f := f) h; omega

theorem le_sum3 {f : Nat → Nat} : ∀ {n a b c}, a < b → b < c → c < n → f a + f b + f c ≤ sumTo f n
  | n + 1, a, b, c, h, h', h'' => by
    simp only [sumTo]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h'' with h'' | h''
    · have := le_sum3 (f := f) h h' h''; omega
    · subst h''; have := le_sum2 (f := f) h h'; omega

/-- If at most one `f i` is 1 and all others are 0, the sum is at most 1. -/
theorem sumTo_le_one {f : Nat → Nat} : ∀ {n}, (∀ i < n, f i ≤ 1) →
    (∀ i < n, ∀ j < n, f i = 1 → f j = 1 → i = j) → sumTo f n ≤ 1
  | 0, _, _ => by simp [sumTo]
  | n + 1, h, u => by
    simp only [sumTo]
    have hn := h n (by omega)
    by_cases h1 : f n = 1
    · have : sumTo f n ≤ sumTo (fun _ => 0) n := sumTo_le fun i hi => by
        have := h i (by omega)
        by_cases h2 : f i = 1
        · have := u i (by omega) n (by omega) h2 h1; omega
        · omega
      rw [sumTo_zero] at this; omega
    · have := sumTo_le_one (f := f) (n := n) (fun i hi => h i (by omega))
        (fun i hi j hj => u i (by omega) j (by omega))
      omega

/-- A positive sum has a last nonzero term. -/
theorem sumTo_top {f : Nat → Nat} : ∀ {n}, 0 < sumTo f n →
    ∃ y < n, f y ≠ 0 ∧ sumTo f n = sumTo f y + f y
  | n + 1, h => by
    by_cases h1 : f n = 0
    · obtain ⟨y, hy, h2, h3⟩ := sumTo_top (f := f) (n := n) (by simp only [sumTo] at h; omega)
      exact ⟨y, by omega, h2, by simp only [sumTo]; omega⟩
    · exact ⟨n, by omega, h1, rfl⟩

/-- 1 if `q` is in the list, else 0. -/
def one (S : List Nat) (q : Nat) : Nat := if q ∈ S then 1 else 0

theorem one_le (S : List Nat) (q : Nat) : one S q ≤ 1 := by simp only [one]; split <;> omega
theorem one_ne {S : List Nat} {q : Nat} : one S q ≠ 0 ↔ q ∈ S := by simp only [one]; split <;> simp_all

/-- A list without repetitions of numbers below `n` is not longer than the sum of its indicator. -/
theorem length_le_sumTo : ∀ (n : Nat) (S : List Nat), S.Nodup → (∀ q ∈ S, q < n) →
    S.length ≤ sumTo (one S) n
  | 0, [], _, _ => Nat.zero_le _
  | 0, a :: _, _, h => absurd (h a (by simp)) (by omega)
  | n + 1, S, hn, h => by
    have ih := length_le_sumTo n (S.erase n) (hn.erase n) (fun q hq => by
      have h1 := h q (List.mem_of_mem_erase hq)
      have h2 : q ≠ n := fun e => by rw [e] at hq; exact hn.not_mem_erase hq
      omega)
    have h3 : sumTo (one (S.erase n)) n ≤ sumTo (one S) n := sumTo_le fun i _ => by
      simp only [one]
      split
      · next h' => simp [List.mem_of_mem_erase h']
      · omega
    simp only [sumTo]
    by_cases hS : n ∈ S
    · have := List.length_erase_of_mem hS
      have := List.length_pos_of_mem hS
      have : one S n = 1 := by simp [one, hS]
      omega
    · rw [List.erase_of_not_mem hS] at ih h3; omega

end Circ

import Circ.Bound

/-! # The bound in machine words -/

namespace Circ

/-! ## Bits of words -/

theorem has_and (a b : UInt64) (i : Nat) : (a &&& b).toNat.testBit i = (a.toNat.testBit i && b.toNat.testBit i) := by
  rw [UInt64.toNat_and, Nat.testBit_and]
theorem has_or (a b : UInt64) (i : Nat) : (a ||| b).toNat.testBit i = (a.toNat.testBit i || b.toNat.testBit i) := by
  rw [UInt64.toNat_or, Nat.testBit_or]
theorem has_not (a : UInt64) {i : Nat} (h : i < 64) : (~~~a).toNat.testBit i = !a.toNat.testBit i := by
  have : (~~~a).toNat = 2 ^ 64 - (a.toNat + 1) := by
    rw [UInt64.toNat_not]; simp [UInt64.size]
  rw [this, Nat.testBit_two_pow_sub_succ a.toNat_lt]
  simp [h]

theorem mem_or (a0 a1 b0 b1 : UInt64) (q : Nat) :
    mem (a0 ||| b0) (a1 ||| b1) q = (mem a0 a1 q || mem b0 b1 q) := by
  simp only [mem]; split <;> rw [has_or]
theorem mem_and (a0 a1 b0 b1 : UInt64) (q : Nat) :
    mem (a0 &&& b0) (a1 &&& b1) q = (mem a0 a1 q && mem b0 b1 q) := by
  simp only [mem]; split <;> rw [has_and]
theorem mem_not (a0 a1 : UInt64) {q : Nat} (h : q < 121) :
    mem (~~~a0) (~~~a1) q = !mem a0 a1 q := by
  simp only [mem]; split <;> rw [has_not _ (by omega)]
theorem mem_zero (q : Nat) : mem 0 0 q = false := by
  simp [mem]

/-! ## Rows of a pair of words -/

/-- The word whose lowest 11 bits are row `x`. -/
def rw (w0 w1 : UInt64) : Nat → UInt64
  | 0 => w0
  | 1 => w0 >>> 11
  | 2 => w0 >>> 22
  | 3 => w0 >>> 33
  | 4 => w0 >>> 44
  | 5 => (w0 >>> 55) ||| (w1 <<< 8)
  | 6 => w1 >>> 3
  | 7 => w1 >>> 14
  | 8 => w1 >>> 25
  | 9 => w1 >>> 36
  | _ => w1 >>> 47

theorem has_shr (a b : UInt64) (i : Nat) (h : b.toNat < 64) :
    (a >>> b).toNat.testBit i = a.toNat.testBit (b.toNat + i) := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h, Nat.testBit_shiftRight]

theorem mem_rw {w0 w1 : UInt64} : ∀ {x y : Nat}, x < 11 → y < 11 → mem w0 w1 (11 * x + y) = true →
    (rw w0 w1 x).toNat.testBit y = true := by
  intro x y hx hy h
  simp only [mem] at h
  match x, hx with
  | 0, _ => rw [ite_eq_left (by omega)] at h; simpa [rw] using h
  | 1, _ => rw [ite_eq_left (by omega)] at h; exact (has_shr w0 11 y (by decide)).trans h
  | 2, _ => rw [ite_eq_left (by omega)] at h; exact (has_shr w0 22 y (by decide)).trans h
  | 3, _ => rw [ite_eq_left (by omega)] at h; exact (has_shr w0 33 y (by decide)).trans h
  | 4, _ => rw [ite_eq_left (by omega)] at h; exact (has_shr w0 44 y (by decide)).trans h
  | 5, _ =>
    simp only [rw]; rw [has_or]
    by_cases hc : 11 * 5 + y < 63
    · rw [ite_eq_left hc] at h
      rw [has_shr w0 55 y (by decide), show (55 : UInt64).toNat + y = 11 * 5 + y from rfl, h, Bool.true_or]
    · rw [ite_eq_right hc] at h
      have : (w1 <<< 8).toNat.testBit y = true := by
        rw [UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        have e : y - (8 : UInt64).toNat % 64 = 11 * 5 + y - 63 := by
          rw [show (8 : UInt64).toNat % 64 = 8 from rfl]; omega
        rw [e, h, show (8 : UInt64).toNat % 64 = 8 from rfl]
        simp; omega
      rw [this, Bool.or_true]
  | 6, _ => rw [ite_eq_right (by omega)] at h; exact (has_shr w1 3 y (by decide)).trans ((congrArg _ (show 3 + y = 11 * 6 + y - 63 by omega)).trans h)
  | 7, _ => rw [ite_eq_right (by omega)] at h; exact (has_shr w1 14 y (by decide)).trans ((congrArg _ (show 14 + y = 11 * 7 + y - 63 by omega)).trans h)
  | 8, _ => rw [ite_eq_right (by omega)] at h; exact (has_shr w1 25 y (by decide)).trans ((congrArg _ (show 25 + y = 11 * 8 + y - 63 by omega)).trans h)
  | 9, _ => rw [ite_eq_right (by omega)] at h; exact (has_shr w1 36 y (by decide)).trans ((congrArg _ (show 36 + y = 11 * 9 + y - 63 by omega)).trans h)
  | 10, _ => rw [ite_eq_right (by omega)] at h; exact (has_shr w1 47 y (by decide)).trans ((congrArg _ (show 47 + y = 11 * 10 + y - 63 by omega)).trans h)

/-! ## The table of rows -/

/-- Number of bits 0..10 of a word. -/
def cnt (w : UInt64) : Nat := bits (w.toNat % 2048) 11

theorem bits_le (m : Nat) : ∀ n, bits m n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by have := bits_le m n; simp only [bits]; split <;> omega

theorem bits_eq (m : Nat) : ∀ n, bits m n = sumTo (fun i => if m.testBit i then 1 else 0) n
  | 0 => rfl
  | n + 1 => by simp only [bits, sumTo, bits_eq m n]

/-- What the table check guarantees for every word. -/
structure Info (t : Tab) (w : UInt64) : Prop where
  low : (t.info w).toNat % 2 ^ 32 < 2 ^ 21
  high : (t.info w).toNat / 2 ^ 32 = ind 1 (cnt w) + 16 * ind 2 (cnt w) + 256 * ind 3 (cnt w) + 4096 * cnt w
  pair : ∀ y z, y < z → z < 11 → w.toNat.testBit y = true → w.toNat.testBit z = true →
    (t.info w).toNat.testBit (y + z) = true

theorem info_mod (t : Tab) (w : UInt64) : t.info w = t.info (UInt64.ofNat (w.toNat % 2048)) := by
  have : w &&& 2047 = UInt64.ofNat (w.toNat % 2048) &&& 2047 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_and, show (2047 : UInt64).toNat = 2 ^ 11 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_ofNat']
    omega
  simp only [Tab.info, this]

theorem info_of_ok {t : Tab} (h : okInf t = true) (w : UInt64) : Info t w := by
  have := allB_iff.mp h (w.toNat % 2048) (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← info_mod] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨h1, h2, fun y z hyz hz hy hz' => ?_⟩
  have := allB_iff.mp (allB_iff.mp h3 z hz) y hyz
  have e : ∀ i < 11, (w.toNat % 2048).testBit i = w.toNat.testBit i := fun i hi => by
    rw [show 2048 = 2 ^ 11 from rfl, Nat.testBit_mod_two_pow]; simp [hi]
  rw [e y (by omega), e z hz, hy, hz'] at this
  simpa using this

/-- A sum of `k` table entries, field by field. -/
def Form (k : Nat) (a : UInt64) (X Y Z : Nat) : Prop :=
  ∃ L C, a.toNat = L + 2 ^ 32 * (X + 16 * Y + 256 * Z + 4096 * C) ∧
    L ≤ k * 2 ^ 21 ∧ X ≤ k ∧ Y ≤ k ∧ Z ≤ k ∧ C ≤ 11 * k

theorem ind_le (k c : Nat) : ind k c ≤ 1 := by simp only [ind]; split <;> omega
theorem ind_mono {k c d : Nat} (h : c ≤ d) : ind k c ≤ ind k d := by simp only [ind]; split <;> split <;> omega

theorem Info.form {t : Tab} {w : UInt64} (h : Info t w) :
    Form 1 (t.info w) (ind 1 (cnt w)) (ind 2 (cnt w)) (ind 3 (cnt w)) :=
  ⟨(t.info w).toNat % 2 ^ 32, cnt w, by rw [← h.high]; omega, by have := h.low; omega,
    ind_le _ _, ind_le _ _, ind_le _ _, bits_le _ 11⟩

theorem Form.add {j k X Y Z X' Y' Z' : Nat} {a b : UInt64} (h : Form j a X Y Z) (h' : Form k b X' Y' Z')
    (hk : j + k ≤ 11) : Form (j + k) (a + b) (X + X') (Y + Y') (Z + Z') := by
  obtain ⟨L, C, e, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨L', C', e', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨L + L', C + C', ?_, by omega, by omega, by omega, by omega, by omega⟩
  rw [UInt64.toNat_add, e, e']
  omega

theorem Form.fields {X Y Z : Nat} {a : UInt64} (h : Form 11 a X Y Z) :
    ((a >>> 32) &&& 15).toNat = X ∧ ((a >>> 36) &&& 15).toNat = Y ∧ ((a >>> 40) &&& 15).toNat = Z := by
  obtain ⟨L, C, e, h1, h2, h3, h4, h5⟩ := h
  have f : ∀ s : UInt64, s.toNat < 64 → ((a >>> s) &&& 15).toNat = a.toNat / 2 ^ s.toNat % 16 := fun s hs => by
    rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]
  rw [f 32 (by decide), f 36 (by decide), f 40 (by decide), e,
    show (32 : UInt64).toNat = 32 from rfl, show (36 : UInt64).toNat = 36 from rfl, show (40 : UInt64).toNat = 40 from rfl]
  refine ⟨by omega, by omega, by omega⟩

/-- Number of bits 0..20. -/
theorem pairs_ge {t : Tab} (h : okInf t = true) (o : UInt64) :
    sumTo (fun s => if o.toNat.testBit s then 1 else 0) 21 ≤ (t.pairs o).toNat := by
  have f : ∀ w : UInt64, (t.info w >>> 44).toNat = cnt w := fun w => by
    have hi := (info_of_ok h w).high
    have := ind_le 1 (cnt w); have := ind_le 2 (cnt w); have := ind_le 3 (cnt w)
    rw [UInt64.toNat_shiftRight, show (44 : UInt64).toNat % 64 = 44 from rfl, Nat.shiftRight_eq_div_pow]
    omega
  have l : ∀ w, cnt w ≤ 11 := fun w => bits_le _ 11
  have e : (t.pairs o).toNat = cnt o + cnt ((o >>> 11) &&& 1023) := by
    simp only [Tab.pairs]; rw [UInt64.toNat_add, f, f]; have := l o; have := l ((o >>> 11) &&& 1023); omega
  rw [e, show 21 = 11 + 10 from rfl, sumTo_split]
  have a1 : sumTo (fun s => if o.toNat.testBit s then 1 else 0) 11 = cnt o := by
    rw [cnt, bits_eq]; apply sumTo_congr; intro i hi
    rw [show 2048 = 2 ^ 11 from rfl, Nat.testBit_mod_two_pow]; simp [hi]
  have a2 : sumTo (fun s => if o.toNat.testBit (11 + s) then 1 else 0) 10 ≤ cnt ((o >>> 11) &&& 1023) := by
    rw [cnt, bits_eq]
    refine Nat.le_trans (Nat.le_of_eq (sumTo_congr fun i hi => ?_)) (Nat.le_add_right _ _)
    rw [show 2048 = 2 ^ 11 from rfl, Nat.testBit_mod_two_pow, has_and, has_shr _ _ _ (by decide),
      show (1023 : UInt64).toNat = 2 ^ 10 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp [hi, show i < 11 by omega, show (11 : UInt64).toNat = 11 from rfl]
  omega

/-- `most` is an upper bound for every admissible choice. -/
theorem most_ge {n1 n2 n3 P : UInt64} {a u v : Nat} (h1 : a ≤ n1.toNat) (h2 : u ≤ n2.toNat) (h3 : v ≤ n3.toNat)
    (h4 : u + 2 * v ≤ P.toNat) (l1 : n1.toNat ≤ 11) (l2 : n2.toNat ≤ 11) (l3 : n3.toNat ≤ 11) (l4 : P.toNat ≤ 22) :
    a + u + v ≤ (most n1 n2 n3 P).toNat := by
  have key : ∀ c : UInt64, c ≤ P → ((P - c) >>> 1).toNat = (P.toNat - c.toNat) / 2 := fun c hc => by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ hc, show (1 : UInt64).toNat % 64 = 1 from rfl,
      Nat.shiftRight_eq_div_pow]
  simp only [most]
  by_cases c : n2 < P
  · have c' := UInt64.lt_iff_toNat_lt.mp c
    rw [ite_eq_left c]
    have k := key n2 (UInt64.le_iff_toNat_le.mpr (by omega))
    split
    · next d => have d' := UInt64.lt_iff_toNat_lt.mp d; rw [UInt64.toNat_add, UInt64.toNat_add]; omega
    · next d => have d' := fun e => d (UInt64.lt_iff_toNat_lt.mpr e); rw [UInt64.toNat_add, UInt64.toNat_add]; omega
  · have c' := fun e => c (UInt64.lt_iff_toNat_lt.mpr e)
    rw [ite_eq_right c]
    have k := key P (UInt64.le_iff_toNat_le.mpr (Nat.le_refl _))
    split
    · next d => have d' := UInt64.lt_iff_toNat_lt.mp d; rw [UInt64.toNat_add, UInt64.toNat_add]; omega
    · next d => have d' := fun e => d (UInt64.lt_iff_toNat_lt.mpr e); rw [UInt64.toNat_add, UInt64.toNat_add]; omega

/-- **The bound in machine words**: a valid set inside the cells of `w` with at least `T` points passes. -/
theorem side_sound {t : Tab} (ht : okInf t = true) {S : List Nat} (hS : V S) {T w0 w1 : UInt64}
    (hw : ∀ q ∈ S, mem w0 w1 q = true) (hT : T.toNat ≤ S.length) : t.side T w0 w1 = true := by
  have I := info_of_ok ht
  -- a row of `S` is contained in the row of `w`
  have hrow : ∀ x < 11, row S x ≤ cnt (rw w0 w1 x) := fun x hx => by
    rw [cnt, bits_eq]; apply sumTo_le; intro y hy
    simp only [one]; split
    · next hm =>
      rw [show 2048 = 2 ^ 11 from rfl, Nat.testBit_mod_two_pow, mem_rw hx hy (hw _ hm)]; simp [hy]
    · omega
  have F := fun x => (I (rw w0 w1 x)).form
  have G := (((((((((( F 0).add (F 1) (by decide)).add (F 2) (by decide)).add (F 3) (by decide)).add (F 4) (by decide)).add
    (F 5) (by decide)).add (F 6) (by decide)).add (F 7) (by decide)).add (F 8) (by decide)).add (F 9) (by decide)).add (F 10) (by decide)
  obtain ⟨g1, g2, g3⟩ := G.fields
  have g1 := (show sumTo (fun x => ind 1 (cnt (rw w0 w1 x))) 11 = _ by simp only [sumTo, Nat.zero_add]).trans g1.symm
  have g2 := (show sumTo (fun x => ind 2 (cnt (rw w0 w1 x))) 11 = _ by simp only [sumTo, Nat.zero_add]).trans g2.symm
  have g3 := (show sumTo (fun x => ind 3 (cnt (rw w0 w1 x))) 11 = _ by simp only [sumTo, Nat.zero_add]).trans g3.symm
  have B : ∀ k, sumTo (fun x => ind k (row S x)) 11 ≤ sumTo (fun x => ind k (cnt (rw w0 w1 x))) 11 :=
    fun k => sumTo_le fun x hx => ind_mono (hrow x hx)
  have L : ∀ k, sumTo (fun x => ind k (cnt (rw w0 w1 x))) 11 ≤ 11 := fun k =>
    Nat.le_trans (sumTo_le (g := fun _ => 1) fun x _ => ind_le _ _) (by decide)
  simp only [Tab.side, Tab.sum11, decide_eq_true_eq]
  generalize ho : (t.info w0 ||| t.info (w0 >>> 11) ||| t.info (w0 >>> 22) ||| t.info (w0 >>> 33) ||| t.info (w0 >>> 44) |||
    t.info ((w0 >>> 55) ||| (w1 <<< 8)) ||| t.info (w1 >>> 3) ||| t.info (w1 >>> 14) ||| t.info (w1 >>> 25) |||
    t.info (w1 >>> 36) ||| t.info (w1 >>> 47)) = o
  have O : ∀ x < 11, ∀ s, (t.info (rw w0 w1 x)).toNat.testBit s = true → o.toNat.testBit s = true := by
    intro x hx s hs
    rw [← ho]; simp only [has_or]
    match x, hx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
      simp only [rw] at hs; simp [hs]
  obtain ⟨a, u, v, e, h1, h2, h3, h4⟩ := bound hS (n1 := sumTo (fun x => ind 1 (cnt (rw w0 w1 x))) 11)
    (n2 := sumTo (fun x => ind 2 (cnt (rw w0 w1 x))) 11) (n3 := sumTo (fun x => ind 3 (cnt (rw w0 w1 x))) 11)
    (P := (t.pairs o).toNat) (occ := fun s => o.toNat.testBit s) (B 1) (B 2) (B 3)
    (fun x hx s ⟨y1, y2, l1, l2, e, m1, m2⟩ => O x hx s (by
      rw [← e]; exact (I _).pair y1 y2 l1 l2 (mem_rw hx (by omega) (hw _ m1)) (mem_rw hx l2 (hw _ m2))))
    (pairs_ge ht o)
  have p22 : (t.pairs o).toNat ≤ 22 := by
    have l : ∀ w, (t.info w >>> 44).toNat ≤ 11 := fun w => by
      have hi := (I w).high
      have := ind_le 1 (cnt w); have := ind_le 2 (cnt w); have := ind_le 3 (cnt w)
      have : cnt w ≤ 11 := bits_le _ 11
      rw [UInt64.toNat_shiftRight, show (44 : UInt64).toNat % 64 = 44 from rfl, Nat.shiftRight_eq_div_pow]
      omega
    have := l o; have := l ((o >>> 11) &&& 1023)
    simp only [Tab.pairs]; rw [UInt64.toNat_add]; omega
  apply UInt64.le_iff_toNat_le.mpr
  refine Nat.le_trans (Nat.le_trans hT (Nat.le_of_eq e)) (most_ge ?_ ?_ ?_ h4 ?_ ?_ ?_ p22)
  · exact Nat.le_trans h1 (Nat.le_of_eq g1)
  · exact Nat.le_trans h2 (Nat.le_of_eq g2)
  · exact Nat.le_trans h3 (Nat.le_of_eq g3)
  · exact Nat.le_trans (Nat.le_of_eq g1.symm) (L 1)
  · exact Nat.le_trans (Nat.le_of_eq g2.symm) (L 2)
  · exact Nat.le_trans (Nat.le_of_eq g3.symm) (L 3)

end Circ

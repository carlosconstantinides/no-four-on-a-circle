import Circ.Sound

/-! # Symmetry, and the way back to the definition -/

namespace Circ

/-! ## The symmetries of the square -/

def flX (q : Nat) : Nat := 11 * (10 - q / 11) + q % 11
def flY (q : Nat) : Nat := 11 * (q / 11) + (10 - q % 11)

theorem flX_c {q : Nat} (_ : q < 121) : cx (flX q) = 10 - cx q ∧ cy (flX q) = cy q := by
  simp only [cx, cy, flX]; omega
theorem flY_c {q : Nat} (_ : q < 121) : cx (flY q) = cx q ∧ cy (flY q) = 10 - cy q := by
  simp only [cx, cy, flY]; omega

theorem V.flX {S : List Nat} (h : V S) : V (S.map flX) :=
  h.map (fun q hq => by simp only [Circ.flX]; omega) (fun a ha b hb e => by simp only [Circ.flX] at e; omega)
    (fun a ha b hb c hc d hd h0 => by
      simp only [detN, (flX_c ha).1, (flX_c ha).2, (flX_c hb).1, (flX_c hb).2, (flX_c hc).1, (flX_c hc).2,
        (flX_c hd).1, (flX_c hd).2, D_flip] at h0
      simp only [detN]; omega)

theorem V.flY {S : List Nat} (h : V S) : V (S.map flY) :=
  h.map (fun q hq => by simp only [Circ.flY]; omega) (fun a ha b hb e => by simp only [Circ.flY] at e; omega)
    (fun a ha b hb c hc d hd h0 => by
      simp only [detN, (flY_c ha).1, (flY_c ha).2, (flY_c hb).1, (flY_c hb).2, (flY_c hc).1, (flY_c hc).2,
        (flY_c hd).1, (flY_c hd).2] at h0
      rw [D_swap, D_flip, D_swap] at h0
      simp only [detN]; omega)

/-- The 8 symmetries: `g` = 0..7. -/
def sym (g q : Nat) : Nat :=
  let q := if g.testBit 0 then flX q else q
  let q := if g.testBit 1 then flY q else q
  if g.testBit 2 then trN q else q

theorem V.sym {S : List Nat} (h : V S) (g : Nat) : V (S.map (sym g)) := by
  have e : S.map (Circ.sym g) =
      ((S.map fun q => if g.testBit 0 then Circ.flX q else q).map fun q => if g.testBit 1 then Circ.flY q else q).map
        fun q => if g.testBit 2 then trN q else q := by
    rw [List.map_map, List.map_map]; rfl
  rw [e]
  have h1 : V (S.map fun q => if g.testBit 0 then Circ.flX q else q) := by
    by_cases c : g.testBit 0 = true
    · simp only [c, ite_true]; exact h.flX
    · simp only [c, ite_false, Bool.false_eq_true, List.map_id']; exact h
  have h2 : V ((S.map fun q => if g.testBit 0 then Circ.flX q else q).map fun q => if g.testBit 1 then Circ.flY q else q) := by
    by_cases c : g.testBit 1 = true
    · simp only [c, ite_true]; exact h1.flY
    · simp only [c, ite_false, Bool.false_eq_true, List.map_id']; exact h1
  by_cases c : g.testBit 2 = true
  · simp only [c, ite_true]; exact h2.tr
  · simp only [c, ite_false, Bool.false_eq_true, List.map_id']; exact h2

/-- The symmetries keep the class of a cell. -/
theorem cls_sym : ∀ g < 8, ∀ q < 121, cls (sym g q) = cls q := by decide +kernel
/-- Every cell of class `i < 10` can be moved to the cell `rep i`. -/
theorem to_rep : ∀ q < 121, cls q < 10 → ∃ g, g < 8 ∧ sym g q = rep (cls q) := by decide +kernel
theorem rep_lt : ∀ i < 10, rep i < 121 := by decide

/-! ## The whole search -/

theorem init_fits (h : okInit = true) {S : List Nat} (hS : V S) {i : Nat} (hi : i < 11)
    (hc : ∀ q ∈ S, i ≤ cls q) : Fits S (init i) := by
  have := allB_iff.mp h i hi
  simp only [Bool.and_eq_true, List.isEmpty_iff] at this
  obtain ⟨h1, h2⟩ := this
  have h3 : ∀ q ∈ S, mem (init i).r0 (init i).r1 q = true ∧ mem (init i).c0 (init i).c1 (trN q) = true := by
    intro q hq
    have := allB_iff.mp h2 q (hS.lt q hq)
    simpa [hc q hq] using this
  exact ⟨fun q hq => (h3 q hq).1, fun q hq => (h3 q hq).2, by simp [h1], by simp [h1]⟩

/-- **If all shares are `true`, there is no valid set of cells with `T` or more points.** -/
theorem no_set (hi : okInf mkTab = true) (ht : okTab mkTab = true) (h0 : okInit = true) {T M : UInt64} {d : Nat}
    (hM : 0 < M.toNat) (h : ∀ k < M.toNat, share T M d k = true) {S : List Nat} (hS : V S) :
    S.length < T.toNat := by
  apply Classical.byContradiction
  intro hT
  have hT : T.toNat ≤ S.length := by omega
  simp only [share, Bool.and_eq_true, allB_iff] at h
  -- downwards: no point has a class below `i`
  have step : ∀ j ≤ 10, (∀ q ∈ S, 10 - j ≤ cls q) → False := by
    intro j
    induction j with
    | zero =>
      intro _ hc
      exact srchP_sound hi ht hS hT hM 1000 (init 10) 0 (fun k hk => (h k hk).2) (init_fits h0 hS (by omega) hc)
    | succ j ih =>
      intro hj hc
      by_cases hq : ∃ q ∈ S, cls q = 10 - (j + 1)
      · obtain ⟨q, hq, e⟩ := hq
        have hlt := hS.lt q hq
        obtain ⟨g, hg, eg⟩ := to_rep q hlt (by omega)
        have hS' := hS.sym g
        have hr : rep (cls q) ∈ S.map (sym g) := eg ▸ List.mem_map.mpr ⟨q, hq, rfl⟩
        have hf : Fits (S.map (sym g)) (init (cls q)) := init_fits h0 hS' (by omega) (by
          intro a ha
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          rw [cls_sym g hg b (hS.lt b hb), e]; exact hc b hb)
        have el : (UInt32.ofNat (rep (cls q))).toNat = rep (cls q) := by
          have := rep_lt (cls q) (by omega)
          rw [UInt32.toNat_ofNat']; omega
        have hf' := take_sound ht hS' hf (p := UInt32.ofNat (rep (cls q))) (by rw [el]; exact hr)
        exact srchP_sound hi ht hS' (by simpa using hT) hM 1000 _ 0 (fun k hk => (h k hk).1 (cls q) (by omega)) hf'
      · exact ih (by omega) (fun q hq' => by
          have := hc q hq'
          have : cls q ≠ 10 - (j + 1) := fun e => hq ⟨q, hq', e⟩
          omega)
  exact step 10 (Nat.le_refl _) (fun q _ => by omega)

/-! ## Back to points with integer coordinates and to the equation of circles and lines -/

/-- The cell of a point. -/
def cell (p : Pt) : Nat := 11 * p.x.toNat + p.y.toNat

theorem cell_c {p : Pt} (h : InGrid 11 p) : cx (cell p) = p.x ∧ cy (cell p) = p.y ∧ cell p < 121 := by
  simp only [InGrid] at h; simp only [cx, cy, cell]; omega

theorem Valid.toV {S : List Pt} (h : Valid 11 S) : V (S.map cell) := by
  have inj : ∀ a ∈ S, ∀ b ∈ S, cell a = cell b → a = b := by
    intro a ha b hb e
    have ca := cell_c (h.inGrid a ha); have cb := cell_c (h.inGrid b hb)
    rw [e] at ca
    cases a; cases b
    simp only [Pt.mk.injEq]
    exact ⟨ca.1.symm.trans cb.1, ca.2.1.symm.trans cb.2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ L : List Pt, L.Nodup → (∀ p ∈ L, p ∈ S) → (L.map cell).Nodup := by
      intro L; induction L with
      | nil => intro _ _; simp
      | cons a L ih =>
        intro h1 h2
        have ⟨h3, h4⟩ := List.nodup_cons.mp h1
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih h4 fun q hq => h2 q (by simp [hq])⟩
        obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
        exact h3 (inj b (h2 b (by simp [hb])) a (h2 a (by simp)) e ▸ hb)
    exact this S h.nodup (fun _ h => h)
  · intro q hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    exact (cell_c (h.inGrid a ha)).2.2
  · intro a ha b hb c hc d hd ab ac ad bc bd cd h0
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    refine h.noFour a' ha' b' hb' c' hc' d' hd' (fun h => ab (by rw [h])) (fun h => ac (by rw [h]))
      (fun h => ad (by rw [h])) (fun h => bc (by rw [h])) (fun h => bd (by rw [h])) (fun h => cd (by rw [h])) ?_
    rw [concyclic_iff]
    have ea := cell_c (h.inGrid _ ha'); have eb := cell_c (h.inGrid _ hb')
    have ec := cell_c (h.inGrid _ hc'); have ed := cell_c (h.inGrid _ hd')
    simpa only [detN, ea.1, ea.2.1, eb.1, eb.2.1, ec.1, ec.2.1, ed.1, ed.2.1] using h0

/-! ## A set with 21 points -/

def S21 : List Pt := [⟨0,0⟩, ⟨0,1⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,9⟩, ⟨2,3⟩, ⟨2,8⟩, ⟨3,4⟩, ⟨4,1⟩, ⟨4,6⟩, ⟨5,10⟩, ⟨6,5⟩, ⟨7,6⟩,
  ⟨7,9⟩, ⟨7,10⟩, ⟨8,3⟩, ⟨9,0⟩, ⟨9,2⟩, ⟨10,2⟩, ⟨10,7⟩, ⟨10,10⟩]

/-! It is enough to look at the quadruples in the order of the list. -/

def ord2 (f : Pt → Pt → Bool) : List Pt → Bool
  | [] => true
  | c :: L => L.all (f c) && ord2 f L
def ord3 (f : Pt → Pt → Pt → Bool) : List Pt → Bool
  | [] => true
  | b :: L => ord2 (f b) L && ord3 f L
def ord4 (f : Pt → Pt → Pt → Pt → Bool) : List Pt → Bool
  | [] => true
  | a :: L => ord3 (f a) L && ord4 f L

theorem ord2_all {f : Pt → Pt → Bool} (s : ∀ a b, f a b = f b a) : ∀ {L}, ord2 f L = true →
    ∀ a ∈ L, ∀ b ∈ L, a ≠ b → f a b = true
  | [], _ => by simp
  | x :: L, h => by
    simp only [ord2, Bool.and_eq_true, List.all_eq_true] at h
    intro a ha b hb ab
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl ab
    · exact h.1 b hb'
    · rw [s]; exact h.1 a ha'
    · exact ord2_all s h.2 a ha' b hb' ab

theorem ord3_all {f : Pt → Pt → Pt → Bool} (s1 : ∀ a b c, f a b c = f b a c) (s2 : ∀ a b c, f a b c = f a c b) :
    ∀ {L}, ord3 f L = true → ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c → f a b c = true
  | [], _ => by simp
  | x :: L, h => by
    simp only [ord3, Bool.and_eq_true] at h
    have h2 := ord2_all (s2 x) h.1
    intro a ha b hb c hc ab ac bc
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact h2 b (List.mem_of_ne_of_mem ab.symm hb) c (List.mem_of_ne_of_mem ac.symm hc) bc
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [s1]; exact h2 a ha' c (List.mem_of_ne_of_mem bc.symm hc) ac
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [s2, s1]; exact h2 a ha' b hb' ab
    · exact ord3_all s1 s2 h.2 a ha' b hb' c hc' ab ac bc

theorem ord4_all {f : Pt → Pt → Pt → Pt → Bool} (s1 : ∀ a b c d, f a b c d = f b a c d)
    (s2 : ∀ a b c d, f a b c d = f a c b d) (s3 : ∀ a b c d, f a b c d = f a b d c) :
    ∀ {L}, ord4 f L = true → ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → f a b c d = true
  | [], _ => by simp
  | x :: L, h => by
    simp only [ord4, Bool.and_eq_true] at h
    have h3 := ord3_all (s2 x) (s3 x) h.1
    intro a ha b hb c hc d hd ab ac ad bc bd cd
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact h3 b (List.mem_of_ne_of_mem ab.symm hb) c (List.mem_of_ne_of_mem ac.symm hc)
        d (List.mem_of_ne_of_mem ad.symm hd) bc bd cd
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [s1]; exact h3 a ha' c (List.mem_of_ne_of_mem bc.symm hc) d (List.mem_of_ne_of_mem bd.symm hd) ac ad cd
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [s2, s1]; exact h3 a ha' b hb' d (List.mem_of_ne_of_mem cd.symm hd) ab ad bd
    rcases List.mem_cons.mp hd with rfl | hd'
    · rw [s3, s2, s1]; exact h3 a ha' b hb' c hc' ab ac bc
    · exact ord4_all s1 s2 s3 h.2 a ha' b hb' c hc' d hd' ab ac ad bc bd cd

def free4 (a b c d : Pt) : Bool := D a.x a.y b.x b.y c.x c.y d.x d.y != 0

theorem free4_iff (a b c d : Pt) : free4 a b c d = true ↔ ¬ Concyclic a b c d := by
  simp [free4, concyclic_iff]

theorem free4_perm {a b c d a' b' c' d' : Pt} (h : Concyclic a b c d ↔ Concyclic a' b' c' d') :
    free4 a b c d = free4 a' b' c' d' := by
  rw [Bool.eq_iff_iff, free4_iff, free4_iff, h]

theorem S21_ord : ord4 free4 S21 = true := by decide +kernel

theorem S21_valid : Valid 11 S21 := by
  refine ⟨by decide, by simp only [InGrid]; decide, fun a ha b hb c hc d hd ab ac ad bc bd cd =>
    (free4_iff a b c d).mp (ord4_all ?_ ?_ ?_ S21_ord a ha b hb c hc d hd ab ac ad bc bd cd)⟩ <;>
  · intro a b c d
    apply free4_perm
    constructor <;> rintro ⟨A, B, C, E, h0, h1, h2, h3, h4⟩ <;> refine ⟨A, B, C, E, h0, ?_, ?_, ?_, ?_⟩ <;> assumption

/-- **a(11) = 21, if the shares are `true`.** -/
theorem max_of_shares (hi : okInf mkTab = true) (ht : okTab mkTab = true) (h0 : okInit = true) {M : UInt64} {d : Nat}
    (hM : 0 < M.toNat) (h : ∀ k < M.toNat, share 22 M d k = true) : IsMax 11 21 := by
  refine ⟨⟨S21, S21_valid, by decide⟩, fun S hS => ?_⟩
  have := no_set hi ht h0 hM h hS.toV
  rw [List.length_map, show (22 : UInt64).toNat = 22 from rfl] at this
  omega

end Circ

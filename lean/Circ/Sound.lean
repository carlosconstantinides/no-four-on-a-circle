import Circ.Words

/-! # Soundness of the search: `true` means that no valid set with `T` points fits the state -/

namespace Circ

/-! ## Cells as machine numbers -/

theorem bit_mem : ∀ p < 121, ∀ q < 121,
    mem (bit0 (UInt32.ofNat p)) (bit1 (UInt32.ofNat p)) q = decide (p = q) ∧
    mem (bit0 (tr (UInt32.ofNat p))) (bit1 (tr (UInt32.ofNat p))) (trN q) = decide (p = q) := by
  decide +kernel

theorem mem_bit {p : UInt32} (hp : p.toNat < 121) {q : Nat} (hq : q < 121) :
    mem (bit0 p) (bit1 p) q = decide (p.toNat = q) := by
  have := (bit_mem p.toNat hp q hq).1
  rwa [UInt32.ofNat_toNat] at this

theorem mem_bit_tr {p : UInt32} (hp : p.toNat < 121) {q : Nat} (hq : q < 121) :
    mem (bit0 (tr p)) (bit1 (tr p)) (trN q) = decide (p.toNat = q) := by
  have := (bit_mem p.toNat hp q hq).2
  rwa [UInt32.ofNat_toNat] at this

theorem trN_lt {q : Nat} (h : q < 121) : trN q < 121 := by simp only [trN]; omega

/-! ## Rows and columns exchanged -/

theorem trN_inj {a b : Nat} (ha : a < 121) (hb : b < 121) (h : trN a = trN b) : a = b := by
  simp only [trN] at h; omega

theorem detN_tr {a b c d : Nat} (ha : a < 121) (hb : b < 121) (hc : c < 121) (hd : d < 121) :
    detN (trN a) (trN b) (trN c) (trN d) = - detN a b c d := by
  have e : ∀ q < 121, cx (trN q) = cy q ∧ cy (trN q) = cx q := fun q hq => by
    simp only [cx, cy, trN]; constructor <;> congr 1 <;> omega
  simp only [detN, (e a ha).1, (e a ha).2, (e b hb).1, (e b hb).2, (e c hc).1, (e c hc).2, (e d hd).1, (e d hd).2]
  exact D_swap _ _ _ _ _ _ _ _

/-- A map of the cells that is injective and changes `detN` at most in its sign maps valid sets to valid sets. -/
theorem V.map {S : List Nat} (h : V S) {f : Nat → Nat} (hl : ∀ q < 121, f q < 121)
    (hi : ∀ a < 121, ∀ b < 121, f a = f b → a = b)
    (hd : ∀ a < 121, ∀ b < 121, ∀ c < 121, ∀ d < 121, detN (f a) (f b) (f c) (f d) = 0 → detN a b c d = 0) :
    V (S.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ L : List Nat, L.Nodup → (∀ q ∈ L, q < 121) → (L.map f).Nodup := by
      intro L; induction L with
      | nil => intro _ _; simp
      | cons a L ih =>
        intro h1 h2
        have ⟨h3, h4⟩ := List.nodup_cons.mp h1
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih h4 fun q hq => h2 q (by simp [hq])⟩
        obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
        exact h3 (hi b (h2 b (by simp [hb])) a (h2 a (by simp)) e ▸ hb)
    exact this S h.nodup h.lt
  · intro q hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    exact hl a (h.lt a ha)
  · intro a ha b hb c hc d hd' ab ac ad bc bd cd h0
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨d', hd'', rfl⟩ := List.mem_map.mp hd'
    exact h.four a' ha' b' hb' c' hc' d' hd'' (fun h => ab (by rw [h])) (fun h => ac (by rw [h]))
      (fun h => ad (by rw [h])) (fun h => bc (by rw [h])) (fun h => bd (by rw [h])) (fun h => cd (by rw [h]))
      (hd a' (h.lt _ ha') b' (h.lt _ hb') c' (h.lt _ hc') d' (h.lt _ hd'') h0)

theorem V.tr {S : List Nat} (h : V S) : V (S.map trN) :=
  h.map (fun _ => trN_lt) (fun _ ha _ hb => trN_inj ha hb) (fun a ha b hb c hc d hd h0 => by
    rw [detN_tr ha hb hc hd] at h0; omega)

/-! ## States -/

/-- The set `S` fits the state: its cells are still allowed, and the chosen points belong to it. -/
structure Fits (S : List Nat) (s : St) : Prop where
  rows : ∀ q ∈ S, mem s.r0 s.r1 q = true
  cols : ∀ q ∈ S, mem s.c0 s.c1 (trN q) = true
  pts : ∀ a ∈ s.pts, a.toNat ∈ S
  inI : ∀ a ∈ s.pts, mem s.i0 s.i1 a.toNat = true ∧ mem s.j0 s.j1 (trN a.toNat) = true

theorem feas_sound {t : Tab} (ht : okInf t = true) {S : List Nat} (hS : V S) {T : UInt64} {s : St}
    (h : Fits S s) (hT : T.toNat ≤ S.length) : s.feas t T = true := by
  simp only [St.feas, Bool.and_eq_true]
  refine ⟨side_sound ht hS h.rows hT, side_sound ht hS.tr ?_ (by simpa using hT)⟩
  intro q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  exact h.cols a ha

theorem drop_sound {S : List Nat} (hS : V S) {s : St} (h : Fits S s) {p : UInt32} (hp : p.toNat < 121)
    (hn : p.toNat ∉ S) : Fits S (s.drop p) := by
  have hne : ∀ q ∈ S, p.toNat ≠ q := fun q hq e => hn (e ▸ hq)
  refine ⟨?_, ?_, h.pts, h.inI⟩
  · intro q hq
    have hl := hS.lt q hq
    simp only [St.drop]
    rw [mem_and, mem_not _ _ hl, mem_bit hp hl, h.rows q hq]; simp [hne q hq]
  · intro q hq
    have hl := hS.lt q hq
    simp only [St.drop]
    rw [mem_and, mem_not _ _ (trN_lt hl), mem_bit_tr hp hl, h.cols q hq]; simp [hne q hq]

/-- The forbidden cells `g` (by rows) and `h` (by columns) contain no points of `S` except chosen ones. -/
def Safe (S : List Nat) (s : St) (p : UInt32) (g0 g1 h0 h1 : UInt64) : Prop :=
  ∀ q ∈ S, (mem g0 g1 q = true → q = p.toNat ∨ ∃ a ∈ s.pts, a.toNat = q) ∧
    (mem h0 h1 (trN q) = true → q = p.toNat ∨ ∃ a ∈ s.pts, a.toNat = q)

theorem finish_sound {S : List Nat} (hS : V S) {s : St} (h : Fits S s) {p : UInt32} (hp : p.toNat ∈ S)
    {g0 g1 h0 h1 : UInt64} (hg : Safe S s p g0 g1 h0 h1) : Fits S (s.finish p g0 g1 h0 h1) := by
  have lp := hS.lt _ hp
  have inI : ∀ q ∈ S, (q = p.toNat ∨ ∃ a ∈ s.pts, a.toNat = q) →
      mem (s.i0 ||| bit0 p) (s.i1 ||| bit1 p) q = true ∧
      mem (s.j0 ||| bit0 (tr p)) (s.j1 ||| bit1 (tr p)) (trN q) = true := by
    intro q hq hc
    have hl := hS.lt q hq
    rw [mem_or, mem_or, mem_bit lp hl, mem_bit_tr lp hl]
    rcases hc with rfl | ⟨a, ha, rfl⟩
    · simp
    · rw [(h.inI a ha).1, (h.inI a ha).2]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    have hl := hS.lt q hq
    simp only [St.finish]
    rw [mem_or, mem_and, mem_not _ _ hl, h.rows q hq]
    by_cases hc : mem g0 g1 q = true
    · rw [(inI q hq ((hg q hq).1 hc)).1, Bool.or_true]
    · simp [hc]
  · intro q hq
    have hl := hS.lt q hq
    simp only [St.finish]
    rw [mem_or, mem_and, mem_not _ _ (trN_lt hl), h.cols q hq]
    by_cases hc : mem h0 h1 (trN q) = true
    · rw [(inI q hq ((hg q hq).2 hc)).2, Bool.or_true]
    · simp [hc]
  · intro a ha
    simp only [St.finish, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hp
    · exact h.pts a ha
  · intro a ha
    simp only [St.finish, List.mem_cons] at ha
    simp only [St.finish]
    rcases ha with rfl | ha
    · exact inI _ hp (.inl rfl)
    · exact inI _ (h.pts a ha) (.inr ⟨a, ha, rfl⟩)

/-- What the table check says about the masks for three points of `S`. -/
theorem masks_safe {t : Tab} (ht : okTab t = true) {S : List Nat} (hS : V S) {s : St} (h : Fits S s)
    {p a b : UInt32} (hp : p.toNat ∈ S) (ha : a ∈ s.pts) (hb : b ∈ s.pts) :
    let k := t.num ((p * 121 + a) * 121 + b)
    Safe S s p (rdN t.msk k) (rdN t.msk (k + 1)) (rdN t.msk (k + 2)) (rdN t.msk (k + 3)) := by
  have lp := hS.lt _ hp; have sa := h.pts a ha; have sb := h.pts b hb
  have la := hS.lt _ sa; have lb := hS.lt _ sb
  have e : (p * 121 + a) * 121 + b = UInt32.ofNat ((p.toNat * 121 + a.toNat) * 121 + b.toNat) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat']
    simp only [UInt32.toNat_add, UInt32.toNat_mul, show (121 : UInt32).toNat = 121 from rfl]
    omega
  have C := allB_iff.mp (allB_iff.mp (allB_iff.mp ht _ lp) _ la) _ lb
  simp only [← e, Bool.and_eq_true] at C
  intro k q hq
  have hl := hS.lt q hq
  have fin : (p.toNat ≠ a.toNat ∧ p.toNat ≠ b.toNat ∧ a.toNat ≠ b.toNat ∧ detN p.toNat a.toNat b.toNat q = 0) →
      q = p.toNat ∨ ∃ a ∈ s.pts, a.toNat = q := by
    intro ⟨n1, n2, n3, hd⟩
    by_cases c1 : p.toNat = q
    · exact .inl c1.symm
    by_cases c2 : a.toNat = q
    · exact .inr ⟨a, ha, c2⟩
    by_cases c3 : b.toNat = q
    · exact .inr ⟨b, hb, c3⟩
    exact absurd hd (hS.four _ hp _ sa _ sb _ hq n1 n2 c1 n3 c2 c3)
  constructor
  · intro hm
    have := allB_iff.mp C.1 q hl
    simp only [Bool.false_eq_true, ite_false] at this
    rw [show mem (rdN t.msk k) (rdN t.msk (k + 1)) q = true from hm] at this
    apply fin; simpa [and_assoc] using this
  · intro hm
    have := allB_iff.mp C.2 q hl
    simp only [ite_true] at this
    rw [show mem (rdN t.msk (k + 2)) (rdN t.msk (k + 3)) (trN q) = true from hm] at this
    apply fin; simpa [and_assoc] using this

theorem Safe.or {S : List Nat} {s : St} {p : UInt32} {g0 g1 h0 h1 g0' g1' h0' h1' : UInt64}
    (h : Safe S s p g0 g1 h0 h1) (h' : Safe S s p g0' g1' h0' h1') :
    Safe S s p (g0 ||| g0') (g1 ||| g1') (h0 ||| h0') (h1 ||| h1') := by
  intro q hq
  rw [mem_or, mem_or, Bool.or_eq_true, Bool.or_eq_true]
  exact ⟨fun c => c.elim (h q hq).1 (h' q hq).1, fun c => c.elim (h q hq).2 (h' q hq).2⟩

theorem takeLoop_sound {t : Tab} (ht : okTab t = true) {S : List Nat} (hS : V S) {s : St} (h : Fits S s)
    {p : UInt32} (hp : p.toNat ∈ S) : ∀ (as bs : List UInt32) (r : UInt32) (g0 g1 h0 h1 : UInt64),
    (∀ a ∈ as, a ∈ s.pts) → (∀ b ∈ bs, b ∈ s.pts) → (bs = [] ∨ ∃ a ∈ s.pts, r = (p * 121 + a) * 121) →
    Safe S s p g0 g1 h0 h1 → Fits S (St.takeLoop t s p as bs r g0 g1 h0 h1) := by
  intro as
  induction as with
  | nil =>
    intro bs
    induction bs with
    | nil => intro r g0 g1 h0 h1 _ _ _ hs; rw [St.takeLoop]; exact finish_sound hS h hp hs
    | cons b bs ih =>
      intro r g0 g1 h0 h1 ha hb hr hs
      obtain ⟨a, haS, rfl⟩ := hr.resolve_left (by simp)
      rw [St.takeLoop]
      exact ih _ _ _ _ _ ha (fun b' h' => hb b' (by simp [h'])) (.inr ⟨a, haS, rfl⟩)
        (hs.or (masks_safe ht hS h hp haS (hb b (by simp))))
  | cons a' as iha =>
    intro bs
    induction bs with
    | nil =>
      intro r g0 g1 h0 h1 ha _ _ hs
      rw [St.takeLoop]
      exact iha _ _ _ _ _ _ (fun x hx => ha x (by simp [hx])) (fun x hx => ha x (by simp [hx]))
        (.inr ⟨a', ha a' (by simp), rfl⟩) hs
    | cons b bs ih =>
      intro r g0 g1 h0 h1 ha hb hr hs
      obtain ⟨a, haS, rfl⟩ := hr.resolve_left (by simp)
      rw [St.takeLoop]
      exact ih _ _ _ _ _ ha (fun b' h' => hb b' (by simp [h'])) (.inr ⟨a, haS, rfl⟩)
        (hs.or (masks_safe ht hS h hp haS (hb b (by simp))))

theorem take_sound {t : Tab} (ht : okTab t = true) {S : List Nat} (hS : V S) {s : St} (h : Fits S s)
    {p : UInt32} (hp : p.toNat ∈ S) : Fits S (s.take t p) :=
  takeLoop_sound ht hS h hp _ _ _ _ _ _ _ (fun _ h => h) (by simp) (.inl rfl) (by
    intro q _; simp [mem_zero])

/-- **Soundness of the search.** -/
theorem srch_sound {t : Tab} (hi : okInf t = true) (ht : okTab t = true) {S : List Nat} (hS : V S) {T : UInt64}
    (hT : T.toNat ≤ S.length) : ∀ (n : Nat) (s : St) (l : UInt32), srch t T n s l = true → ¬ Fits S s := by
  intro n
  induction n with
  | zero => intro s l h; simp [srch] at h
  | succ n ih =>
    intro s l h hf
    rw [srch] at h
    by_cases h0 : s.free l = 0
    · by_cases h1 : pick t T s = 63
      · simp [h0, h1] at h
      · exact ih s (pick t T s) (by simpa [h0, h1] using h) hf
    · by_cases hp : cellOf l (s.free l).log2 < 121
      · have hp' : (cellOf l (s.free l).log2).toNat < 121 := UInt32.lt_iff_toNat_lt.mp hp
        simp only [h0, hp, ite_true, ite_false] at h
        by_cases hm : (cellOf l (s.free l).log2).toNat ∈ S
        · have hf' := take_sound ht hS hf hm
          simp only [feas_sound hi hS hf' hT, ite_true] at h
          split at h
          · next hu => exact ih _ l hu hf'
          · simp at h
        · have hf' := drop_sound hS hf hp' hm
          simp only [feas_sound hi hS hf' hT, ite_true] at h
          (repeat' split at h) <;> first | exact ih _ l h hf' | simp at h
      · simp [h0, hp] at h

/-- **Soundness of the split into shares**: if all `M` shares are `true`, no valid set fits. -/
theorem srchP_sound {t : Tab} (hi : okInf t = true) (ht : okTab t = true) {S : List Nat} (hS : V S) {T M : UInt64}
    (hT : T.toNat ≤ S.length) (hM : 0 < M.toNat) {d : Nat} : ∀ (n : Nat) (s : St) (l : UInt32),
    (∀ k < M.toNat, srchP t T M (UInt64.ofNat k) d n s l = true) → ¬ Fits S s := by
  intro n
  induction n with
  | zero => intro s l h; have := h 0 hM; simp [srchP] at this
  | succ n ih =>
    intro s l h hf
    by_cases hd : s.pts.length = d
    · -- the state belongs to one of the shares
      have hk : (s.hash % M).toNat < M.toNat := by
        rw [UInt64.toNat_mod]; exact Nat.mod_lt _ hM
      have := h _ hk
      rw [srchP, UInt64.ofNat_toNat] at this
      simp only [hd, ite_true] at this
      exact srch_sound hi ht hS hT n s l this hf
    · by_cases h0 : s.free l = 0
      · by_cases h1 : pick t T s = 63
        · have := h 0 hM
          rw [srchP] at this; simp [hd, h0, h1] at this
        · refine ih s (pick t T s) (fun k hk => ?_) hf
          have := h k hk
          rw [srchP] at this; simpa [hd, h0, h1] using this
      · by_cases hp : cellOf l (s.free l).log2 < 121
        · have hp' : (cellOf l (s.free l).log2).toNat < 121 := UInt32.lt_iff_toNat_lt.mp hp
          by_cases hm : (cellOf l (s.free l).log2).toNat ∈ S
          · have hf' := take_sound ht hS hf hm
            refine ih _ l (fun k hk => ?_) hf'
            have := h k hk
            rw [srchP] at this
            simp only [hd, h0, hp, ite_true, ite_false, feas_sound hi hS hf' hT] at this
            split at this
            · next hu => exact hu
            · simp at this
          · have hf' := drop_sound hS hf hp' hm
            refine ih _ l (fun k hk => ?_) hf'
            have := h k hk
            rw [srchP] at this
            simp only [hd, h0, hp, ite_true, ite_false, feas_sound hi hS hf' hT] at this
            (repeat' split at this) <;> first | exact this | simp at this
        · have := h 0 hM
          rw [srchP] at this; simp [hd, h0, hp] at this

end Circ
